import Frame43
import Small43

/-! The nine-vertex equality case at k = 3. All finite checks use kernel reduction. -/

open SimpleGraph Finset
namespace Isolation43.Nine

/-- Six cyclic groups of sizes 1, 2, 1, 2, 1, 2. -/
def group (x : Fin 9) : Fin 6 :=
  (#v[0, 1, 1, 2, 3, 3, 4, 5, 5] : Vector (Fin 6) 9).get x

def joined (x y : Fin 9) : Prop :=
  x ≠ y ∧ (group x = group y ∨ group x + 1 = group y ∨ group y + 1 = group x)

def graph : SimpleGraph (Fin 9) where
  Adj := joined
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,
    h.2.elim (fun e ↦ Or.inl e.symm) (fun e ↦ Or.inr e.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

local instance decAdj : DecidableRel graph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧
    (group x = group y ∨ group x + 1 = group y ∨ group y + 1 = group x)))

local instance decNear (x y : Fin 9) : Decidable (Near graph x y) :=
  inferInstanceAs (Decidable (y = x ∨ graph.Adj x y))

/-- The first point of each group. -/
def anchor (i : Fin 6) : Fin 9 :=
  (#v[0, 1, 3, 4, 6, 7] : Vector (Fin 9) 6).get i

theorem frame : Frame graph anchor :=
  ⟨(show ∀ ⦃i j⦄, anchor i = anchor j → i = j by decide),
   (by decide), (by decide)⟩

theorem vertex : VertexOK graph :=
  frame.vertexOK (by decide)

/-- For an edge in adjacent groups r and r+1 use groups r+3 and r+4. -/
def witness (x y : Fin 9) : Finset (Fin 9) :=
  let r := if group y + 1 = group x then group y else group x
  univ.filter fun w ↦ group w = r + 3 ∨ group w = r + 4

theorem table : ∀ x y, graph.Adj x y →
    graph.IsNClique 3 (witness x y) ∧
    ∀ w ∈ witness x y, ¬ Near graph x w ∧ ¬ Near graph y w := by
  decide

theorem remote : Remote graph 3 :=
  fun x y h ↦ ⟨witness x y, table x y h⟩

theorem three : 3 ≤ iota graph 3 :=
  (edge_criterion vertex.1 (by decide) (by decide)).mpr remote

theorem edge : EdgeOK graph :=
  vertex.edgeOK (by decide)

end Isolation43.Nine
