import Frame43
import Small43
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! The distance-two equality construction. Each large clique has two ports and m
other points, so the target clique size is k = m+1. -/

open SimpleGraph Finset
namespace Isolation43.Overlap

abbrev Index (m : ℕ) := Bool ⊕ Fin m
abbrev Point (m : ℕ) := (Bool × Index m) ⊕ Bool

variable {m : ℕ}

def joined : Point m → Point m → Prop
  | .inl (s, i), .inl (t, j) => s = t ∧ i ≠ j
  | .inl (_, i), .inr p => i = .inl p
  | .inr p, .inl (_, i) => i = .inl p
  | .inr _, .inr _ => False

theorem symmetry : ∀ a b : Point m, joined a b → joined b a
  | .inl (_, _), .inl (_, _), h => ⟨h.1.symm, h.2.symm⟩
  | .inl (_, _), .inr _, h => h
  | .inr _, .inl (_, _), h => h
  | .inr _, .inr _, h => h

theorem no_loop : ∀ a : Point m, ¬ joined a a
  | .inl (_, _), h => h.2 rfl
  | .inr _, h => h

def graph (m : ℕ) : SimpleGraph (Point m) where
  Adj := joined
  symm := ⟨symmetry⟩
  loopless := ⟨no_loop⟩

theorem order (m : ℕ) : Fintype.card (Point m) = 2 * (m + 1) + 4 := by
  simp [Point, Index, Fintype.card_sum, Fintype.card_prod, Nat.mul_add, Nat.add_comm,
    Nat.add_assoc]

def point (s : Bool) (i : Index m) : Point m := .inl (s, i)

theorem point_inj (s : Bool) : Function.Injective (point (m := m) s) :=
  fun _ _ e ↦ congrArg Prod.snd (Sum.inl.inj e)

def port (s p : Bool) : Point m := point s (.inl p)

/-- Clockwise through the two ports of the first clique, the first new point,
the two ports of the second clique, and the second new point. -/
def anchor (m : ℕ) : Fin 6 → Point m
  | 0 => port false false
  | 1 => port false true
  | 2 => .inr true
  | 3 => port true true
  | 4 => port true false
  | 5 => .inr false

theorem anchor_injective (m : ℕ) : Function.Injective (anchor m) := by
  simp [Function.Injective, Fin.forall_fin_succ, anchor, port, point]

theorem anchor_step (m : ℕ) : ∀ i, (graph m).Adj (anchor m i) (anchor m (i+1)) := by
  simp [Fin.forall_fin_succ, anchor, port, point, graph, joined]

theorem port_near (s p : Bool) (i : Index m) : Near (graph m) (port s p) (point s i) :=
  if eq : .inl p = i then Or.inl (congrArg (point s) eq.symm)
  else Or.inr (show joined (port s p) (point s i) from ⟨rfl, eq⟩)

theorem contacts : ∀ v : Point m, ∃ i j, i ≠ j ∧
    Near (graph m) (anchor m i) v ∧ Near (graph m) (anchor m j) v
  | .inl (false, i) =>
    ⟨0, 1, by decide, port_near false false i, port_near false true i⟩
  | .inl (true, i) =>
    ⟨3, 4, by decide, port_near true true i, port_near true false i⟩
  | .inr true => ⟨1, 3, by decide, Or.inr rfl, Or.inr rfl⟩
  | .inr false => ⟨0, 4, by decide, Or.inr rfl, Or.inr rfl⟩

theorem frame (m : ℕ) : Frame (graph m) (anchor m) :=
  ⟨anchor_injective m, anchor_step m, contacts⟩

theorem vertex (m : ℕ) : VertexOK (graph m) :=
  (frame m).vertexOK (by have h := order m; omega)

theorem edge (m : ℕ) : EdgeOK (graph m) :=
  (vertex m).edgeOK (by have h := order m; omega)

/-- Omit the single port incident to a specified connector. -/
def witness (m : ℕ) (s p : Bool) : Finset (Point m) :=
  ((univ : Finset (Index m)).erase (.inl p)).image (point s)

theorem witness_mem {v : Point m} {s p : Bool} (h : v ∈ witness m s p) :
    ∃ i : Index m, i ≠ .inl p ∧ point s i = v :=
  let ⟨i, hi, e⟩ := mem_image.mp h
  ⟨i, (mem_erase.mp hi).1, e⟩

theorem witness_card (m : ℕ) (s p : Bool) : (witness m s p).card = m+1 :=
  (card_image_of_injective _ (point_inj s)).trans
    ((card_erase_of_mem (mem_univ (.inl p : Index m))).trans
      (show (univ : Finset (Index m)).card - 1 = m+1 by
        simp [Index, Fintype.card_sum, Nat.add_comm]))

theorem witness_clique (m : ℕ) (s p : Bool) :
    (graph m).IsNClique (m+1) (witness m s p) :=
  ⟨fun ⦃a⦄ ha ⦃b⦄ hb ne ↦
    let ⟨i, _, ei⟩ := witness_mem ha
    let ⟨j, _, ej⟩ := witness_mem hb
    have neq : i ≠ j := fun h ↦ ne (ei.symm.trans ((congrArg (point s) h).trans ej))
    have adj : (graph m).Adj (point s i) (point s j) := ⟨rfl, neq⟩
    show (graph m).Adj a b from ei ▸ ej ▸ adj,
   witness_card m s p⟩

theorem other_far {s p : Bool} {v : Point m} (i : Index m)
    (hv : v ∈ witness m (!s) p) : ¬ Near (graph m) (point s i) v :=
  let ⟨j, _, ej⟩ := witness_mem hv
  have ne : (!s) ≠ s := by simp
  have far : ¬ Near (graph m) (point s i) (point (!s) j) := fun h ↦
    h.elim (fun e ↦ ne (congrArg Prod.fst (Sum.inl.inj e))) (fun e ↦ ne e.1.symm)
  ej ▸ far

theorem connector_far {s p : Bool} {v : Point m}
    (hv : v ∈ witness m s p) : ¬ Near (graph m) (.inr p) v :=
  let ⟨j, nj, ej⟩ := witness_mem hv
  have far : ¬ Near (graph m) (.inr p) (point s j) := fun h ↦
    h.elim (fun e ↦ nomatch e) (fun e ↦ nj e)
  ej ▸ far

theorem every_edge : ∀ a b : Point m, (graph m).Adj a b →
    ∃ W : Finset (Point m), (graph m).IsNClique (m+1) W ∧
    ∀ w ∈ W, ¬ Near (graph m) a w ∧ ¬ Near (graph m) b w
  | .inl (s, i), .inl (t, j), h =>
    have e : s = t := h.1
    ⟨_, witness_clique m (!s) false, fun w hw ↦
      have far : ¬ Near (graph m) (point s j) w := other_far j hw
      ⟨other_far i hw, show ¬ Near (graph m) (point t j) w from e ▸ far⟩⟩
  | .inl (s, i), .inr p, _ =>
    ⟨_, witness_clique m (!s) p, fun _ hw ↦ ⟨other_far i hw, connector_far hw⟩⟩
  | .inr p, .inl (s, i), _ =>
    ⟨_, witness_clique m (!s) p, fun _ hw ↦ ⟨connector_far hw, other_far i hw⟩⟩
  | .inr _, .inr _, h => False.elim h

theorem remote (m : ℕ) : Remote (graph m) (m+1) := every_edge

theorem three (m : ℕ) : 3 ≤ iota (graph m) (m+1) :=
  (edge_criterion (vertex m).1 (by omega) (by have h := order m; omega)).mpr (remote m)

end Isolation43.Overlap
