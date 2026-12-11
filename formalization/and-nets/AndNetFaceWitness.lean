import AndNetSubstitution

/-! Restrict a Boolean network to a coordinate face. The distinguished
coordinate has index `none`, and the retained coordinates have indices
`some i`. -/

namespace AndNetSubstitution

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
def faceMap (f : (Option ι → Bool) → (Option ι → Bool)) (b : Bool)
    (x : ι → Bool) : ι → Bool :=
  retain (f (extend x b))

theorem faceMap_arc_iff (f : (Option ι → Bool) → (Option ι → Bool))
    (b : Bool) (x : ι → Bool) (j i : ι) (p : Bool) :
    Arc (faceMap f b) x j i p ↔ Arc f (extend x b) (some j) (some i) p := by
  simp only [Arc, faceMap, retain, flip_extend_some, extend]

theorem faceMap_walk (f : (Option ι → Bool) → (Option ι → Bool))
    (b : Bool) (x : ι → Bool) {j i : ι} {p : Bool}
    (w : SignedWalk (Arc (faceMap f b) x) j i p) :
    SignedWalk (Arc f (extend x b)) (some j) (some i) p := by
  induction w with
  | nil j => exact .nil (some j)
  | @cons j k _ p _ edge _ ih => exact .cons ((faceMap_arc_iff f b x j k p).mp edge) ih

/-- The local signed graph of a clamped face is induced on the remaining
coordinates, with each edge at the same extended state. -/
theorem noLocalNegativeWalk_faceMap (f : (Option ι → Bool) → (Option ι → Bool))
    (h : NoLocalNegativeWalk f) (b : Bool) : NoLocalNegativeWalk (faceMap f b) := by
  intro x i w
  exact h _ _ (faceMap_walk f b x w)

omit [DecidableEq ι] in
/-- If a face restriction has a fixed point but the whole map has none,
only the clamped row disagrees at its extended state. -/
theorem sole_face_disagreement (f : (Option ι → Bool) → (Option ι → Bool))
    (noFixed : ∀ z, f z ≠ z) (b : Bool) (x : ι → Bool) (fixed : faceMap f b x = x) :
    f (extend x b) none ≠ b ∧ ∀ i, f (extend x b) (some i) = x i := by
  have agrees (i : ι) : f (extend x b) (some i) = x i := congrFun fixed i
  refine ⟨fun h => noFixed (extend x b) ?_, agrees⟩
  funext i
  cases i with
  | none => exact h
  | some i => exact agrees i

end AndNetSubstitution
