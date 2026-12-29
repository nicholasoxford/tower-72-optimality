import Model

/-! A verified multiple-budget branch-and-bound traversal. No assumption on
    the sign of an input score or cap. Minima over the current domains shift
    scores into the nonnegative cone. -/
namespace Tower
open Finset

structure Rule where
  cost : G → O → Int
  cap : Int

def Pass (r : Rule) (d : D) : Prop := (∑ g : G, r.cost g (d g)) ≤ r.cap

namespace BudgetSearch
abbrev Dom := G → List O

structure Normal where
  val : G → Nat → Int
  cap : Int

def floorAt (dom : Dom) (r : Rule) (g : G) :=
  ((dom g).map (r.cost g)).min?.getD 0

theorem floor_le {dom : Dom} (r : Rule) {g : G} {x : O} (h : x ∈ dom g) :
    floorAt dom r g ≤ r.cost g x := by
  have hm : r.cost g x ∈ (dom g).map (r.cost g) := List.mem_map_of_mem h
  unfold floorAt
  cases hv : ((dom g).map (r.cost g)).min? with
  | none => rw [List.min?_eq_none_iff.mp hv] at hm; contradiction
  | some a => exact (List.min?_eq_some_iff.mp hv).2 _ hm

-- Store each score once, even when it contributes to many different subtrees.
@[noinline] def normalize (dom : Dom) (r : Rule) : Normal :=
  let raw : Vector (Array Int) 12 := Vector.ofFn fun g => ((dom g).map (r.cost g)).toArray
  let low : Vector Int 12 := Vector.ofFn fun g => raw[g.val].toList.min?.getD 0
  ⟨fun g i => raw[g.val][i]?.getD 0 - low[g.val], r.cap - ∑ g : G, low[g.val]⟩

theorem val_eq (dom : Dom) (r : Rule) (g : G) (i : Fin (dom g).length) :
    (normalize dom r).val g i.val = r.cost g ((dom g).get i) - floorAt dom r g := by
  have hi : i.val < ((dom g).map (r.cost g)).length := by simp
  simp only [normalize,Vector.getElem_ofFn,Fin.eta,List.toList_toArray,
    List.getElem?_toArray,List.getElem?_eq_getElem hi,Option.getD_some,
    List.getElem_map,List.get_eq_getElem,floorAt]

theorem cap_eq (dom : Dom) (r : Rule) :
    (normalize dom r).cap = r.cap - ∑ g : G, floorAt dom r g := by
  simp only [normalize,Vector.getElem_ofFn,Fin.eta,List.toList_toArray,floorAt]

def Good (r : Normal) (i : G → Nat) (gs : List G) (b : Int) : Prop :=
  (∀ g, 0 ≤ r.val g (i g)) ∧ (gs.map (fun g => r.val g (i g))).sum ≤ b

theorem good_start (dom : Dom) (r : Rule) (d : D)
    (i : ∀ g, Fin (dom g).length) (hi : ∀ g, (dom g).get (i g) = d g)
    (hr : Pass r d) :
    Good (normalize dom r) (fun g => (i g).val) (List.finRange 12) (normalize dom r).cap := by
  constructor
  · intro g
    rw [val_eq]
    exact sub_nonneg.mpr (floor_le _ (List.get_mem _ _))
  · rw [← List.sum_toFinset _ (List.nodup_finRange 12),List.toFinset_finRange,cap_eq]
    simp only [val_eq,hi]
    rw [Finset.sum_sub_distrib]
    exact sub_le_sub hr (le_refl _)

def fits : List Int → List Int → Bool
  | x::xs, y::ys => decide (y ≤ x) && fits xs ys
  | _, _ => true

def spend : List Int → List Int → List Int
  | x::xs, y::ys => (x-y)::spend xs ys
  | _, _ => []

abbrev Cell := O × List Int
def entry (dom : Dom) (rs : List Normal) (g : G) (j : Fin (dom g).length) : Cell :=
  ((dom g).get j, rs.map fun r => r.val g j.val)

def table (dom : Dom) (rs : List Normal) (g : G) : List Cell :=
  (List.ofFn (entry dom rs g)).filter (fun p => fits (rs.map Normal.cap) p.2)
theorem fits_good (rs : List Normal) (bs : List Int) (i : G → Nat) (gs : List G)
    (h : List.Forall₂ (fun r b => Good r i gs b) rs bs) (g : G) (hg : g ∈ gs) :
    fits bs (rs.map (fun r => r.val g (i g))) = true := by
  induction h with
  | nil => rfl
  | @cons r b _ _ h _ ih =>
    have le : r.val g (i g) ≤ b := by
      apply le_trans _ h.2
      apply List.single_le_sum
      · intro x hx
        rcases List.mem_map.mp hx with ⟨j,_,rfl⟩
        exact h.1 j
      · exact List.mem_map_of_mem hg
    simp only [List.map_cons,fits,decide_eq_true le,ih,Bool.and_self]

theorem spend_good (rs : List Normal) (bs : List Int) (i : G → Nat) (g : G) (gs : List G)
    (h : List.Forall₂ (fun r b => Good r i (g::gs) b) rs bs) :
    List.Forall₂ (fun r b => Good r i gs b) rs (spend bs (rs.map (fun r => r.val g (i g)))) := by
  induction h with
  | nil => exact .nil
  | @cons r b _ _ h _ ih =>
    have hle := h.2
    simp only [List.map_cons,List.sum_cons] at hle
    exact .cons ⟨h.1,by dsimp only; omega⟩ ih

theorem full_good (dom : Dom) (rs : List Rule) (d : D)
    (i : ∀ g, Fin (dom g).length) (hi : ∀ g, (dom g).get (i g) = d g)
    (hr : ∀ r ∈ rs, Pass r d) :
    List.Forall₂ (fun r b => Good r (fun g => (i g).val) (List.finRange 12) b)
      (rs.map (normalize dom)) ((rs.map (normalize dom)).map Normal.cap) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    exact .cons (good_start dom r d i hi (hr r (by simp)))
      (ih fun s hs => hr s (List.mem_cons_of_mem _ hs))

theorem in_table (dom : Dom) (rs : List Normal) (i : ∀ g, Fin (dom g).length)
    (h : List.Forall₂ (fun r b => Good r (fun g => (i g).val) (List.finRange 12) b)
      rs (rs.map Normal.cap)) (g : G) :
    entry dom rs g (i g) ∈ table dom rs g := by
  exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i g,rfl⟩,
    fits_good _ _ _ _ h g (List.mem_finRange g)⟩

def dfs : List (List Cell) → List Int → List (List O)
  | [], _ => [[]]
  | t::ts, bs => t.flatMap fun e =>
      if fits bs e.2 then (dfs ts (spend bs e.2)).map (e.1 :: ·) else []

theorem dfs_complete (dom : Dom) (rs : List Normal) (i : ∀ g, Fin (dom g).length)
    (h : List.Forall₂ (fun r b => Good r (fun g => (i g).val) (List.finRange 12) b)
      rs (rs.map Normal.cap)) (gs : List G) (bs : List Int)
    (p : List.Forall₂ (fun r b => Good r (fun g => (i g).val) gs b) rs bs) :
    gs.map (fun g => (dom g).get (i g)) ∈ dfs (gs.map (table dom rs)) bs := by
  induction gs generalizing bs with
  | nil => simp [dfs]
  | cons g gs ih =>
    rw [List.map_cons,List.map_cons,dfs,List.mem_flatMap]
    refine ⟨_,in_table dom rs i h g,?_⟩
    have hf : fits bs (entry dom rs g (i g)).2 = true := fits_good _ _ _ _ p g (by simp)
    rw [if_pos hf]
    exact List.mem_map_of_mem (f := fun t => (entry dom rs g (i g)).1 :: t)
      (ih _ (spend_good _ _ _ _ _ p))

-- Store the domain before all rules are evaluated.
def atGroup (ds : Vector (List O) 12) : Dom := fun g => ds[g.val]
theorem cached_eq (f : Dom) : atGroup (Vector.ofFn f) = f := by
  funext g
  simp only [atGroup,Vector.getElem_ofFn,Fin.eta]

end BudgetSearch
open BudgetSearch

@[noinline] def trimmed (dom : G → List O) (r : Rule) : Vector (List O) 12 :=
  let rs := [normalize dom r]
  Vector.ofFn (fun g => (table dom rs g).map Prod.fst)

def trim (dom : G → List O) (r : Rule) : G → List O :=
  atGroup (trimmed dom r)

theorem trim_complete (dom : G → List O) (r : Rule) (d : D)
    (hd : ∀ g, d g ∈ dom g) (hr : Pass r d) : ∀ g, d g ∈ trim dom r g := by
  choose i hi using (fun g => List.mem_iff_get.mp (hd g))
  have h := full_good dom [r] d i hi (by simpa)
  intro g
  simp only [trim,trimmed,atGroup,Vector.getElem_ofFn,Fin.eta]
  exact List.mem_map.mpr ⟨_,in_table dom _ i h g,hi g⟩

def run (dom : G → List O) (rules : List Rule) : List (List O) :=
  let ds := atGroup (Vector.ofFn dom)
  let rs := rules.map (normalize ds)
  dfs (List.ofFn (table ds rs)) (rs.map Normal.cap)

theorem complete (dom : G → List O) (rules : List Rule) (d : D)
    (hd : ∀ g, d g ∈ dom g) (hr : ∀ r ∈ rules, Pass r d) :
    List.ofFn d ∈ run dom rules := by
  choose i hi using (fun g => List.mem_iff_get.mp (hd g))
  have h := full_good dom rules d i hi hr
  have fin := dfs_complete dom _ i h _ _ h
  simpa only [run,cached_eq,hi,List.ofFn_eq_map] using fin
-- Compile the complete two-stage screening computation with shared tables.
def runWithTrim (dom : G → List O) (r : Rule) (rules : List Rule) : List (List O) :=
  let ds := trimmed dom r
  run (atGroup ds) rules

theorem completeWithTrim (dom : G → List O) (r : Rule) (rules : List Rule) (d : D)
    (hd : ∀ g, d g ∈ dom g) (h0 : Pass r d) (hr : ∀ s ∈ rules, Pass s d) :
    List.ofFn d ∈ runWithTrim dom r rules :=
  complete (trim dom r) rules d (trim_complete dom r d hd h0) hr

end Tower
