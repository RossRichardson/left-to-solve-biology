import AndNetSubstitution

/-! Positive descendant cones in a fixed-point-free AND-net. -/

namespace AndNetSubstitution.DescendantCones

open Relation

variable {ι : Type*} [DecidableEq ι]

abbrev Rows (ι : Type*) := ι → List (ι × Bool)

def net (rows : Rows ι) (x : ι → Bool) (i : ι) : Bool := evalRow (rows i) x

def Positive (rows : Rows ι) (u v : ι) : Prop := (u, true) ∈ rows v

def Negative (rows : Rows ι) (u v : ι) : Prop := (u, false) ∈ rows v

abbrev Reaches (rows : Rows ι) := ReflTransGen (Positive rows)

/-- In the face where `w` is clamped to zero, all retained coordinates agree
with their update. The equation of the clamped coordinate is omitted. -/
def ZeroFaceFixed (rows : Rows ι) (w : ι) : Prop :=
  ∃ x : ι → Bool, x w = false ∧ ∀ i, i ≠ w → net rows x i = x i

omit [DecidableEq ι] in
private theorem literal_true {rows : Rows ι} {x : ι → Bool} {u v : ι} {p : Bool}
    (h : net rows x v = true) (lit : (u, p) ∈ rows v) : x u = p := by
  unfold net evalRow at h
  simpa using List.all_eq_true.mp h (u, p) lit

private theorem active_literal {rows : Rows ι} {x : ι → Bool} {u v : ι} {p : Bool}
    (h : net rows x v = true) (lit : (u, p) ∈ rows v) : Arc (net rows) x u v (!p) := by
  have hbit := literal_true h lit
  have hflip : net rows (flip x u) v = false := by
    cases he : net rows (flip x u) v with
    | false => rfl
    | true =>
      have hbad := literal_true he lit
      cases p <;> simp [flip, hbit] at hbad
  unfold Arc SignedChange
  rw [h, hflip, hbit]
  cases p <;> decide

private theorem zero_face_wants_one {rows : Rows ι} {w : ι} {x : ι → Bool}
    (hfixed : ∀ y, net rows y ≠ y) (hzero : x w = false)
    (hface : ∀ i, i ≠ w → net rows x i = x i) : net rows x w = true := by
  cases h : net rows x w with
  | true => rfl
  | false =>
    exfalso
    apply hfixed x
    funext i
    by_cases hi : i = w
    · subst i
      exact h.trans hzero.symm
    · exact hface i hi

private theorem positive_walk_at_face {rows : Rows ι} {w u : ι} {x : ι → Bool}
    (hface : ∀ i, i ≠ w → net rows x i = x i) (hw : net rows x w = true)
    (path : Reaches rows u w) :
    net rows x u = true ∧ SignedWalk (Arc (net rows) x) u w false := by
  induction path using ReflTransGen.head_induction_on with
  | refl => exact ⟨hw, .nil w⟩
  | @head a b edge _ ih =>
    have ha : net rows x a = true := by
      by_cases he : a = w
      · simpa [he] using hw
      · exact (hface a he).trans (literal_true ih.1 edge)
    exact ⟨ha, .cons (active_literal ih.1 edge) ih.2⟩

/-- The endpoints of a negative edge cannot have a common positive descendant.
Positive reachability includes paths of length zero. -/
theorem no_common_descendant {rows : Rows ι} {u v w : ι}
    (hfixed : ∀ x, net rows x ≠ x) (hface : ZeroFaceFixed rows w)
    (hloc : NoLocalNegativeWalk (net rows)) (edge : Negative rows u v)
    (fromU : Reaches rows u w) (fromV : Reaches rows v w) : False := by
  obtain ⟨x, hzero, hagree⟩ := hface
  have hw := zero_face_wants_one hfixed hzero hagree
  obtain ⟨hu, _⟩ := positive_walk_at_face hagree hw fromU
  obtain ⟨hv, walk⟩ := positive_walk_at_face hagree hw fromV
  by_cases he : u = w
  · subst u
    exact hloc x w (.cons (active_literal hv edge) walk)
  · have hu' := (hagree u he).symm.trans hu
    have hnot := literal_true hv edge
    rw [hu'] at hnot
    contradiction

theorem disjoint_descendant_cones {rows : Rows ι} {u v : ι}
    (hfixed : ∀ x, net rows x ≠ x) (hface : ∀ w, ZeroFaceFixed rows w)
    (hloc : NoLocalNegativeWalk (net rows)) (edge : Negative rows u v) :
    Disjoint {w | Reaches rows u w} {w | Reaches rows v w} := by
  rw [Set.disjoint_left]
  exact fun w hu hv => no_common_descendant hfixed (hface w) hloc edge hu hv

/-- A positive cycle would force the zero-clamped coordinate to be one. -/
theorem positive_acyclic {rows : Rows ι}
    (hfixed : ∀ x, net rows x ≠ x) (hface : ∀ w, ZeroFaceFixed rows w) (w : ι) :
    ¬ TransGen (Positive rows) w w := by
  intro cycle
  obtain ⟨u, edge, path⟩ := TransGen.head'_iff.mp cycle
  obtain ⟨x, hzero, hagree⟩ := hface w
  have hw := zero_face_wants_one hfixed hzero hagree
  have hrow := (positive_walk_at_face hagree hw path).1
  have hbit := literal_true hrow edge
  rw [hzero] at hbit
  contradiction

def PositiveSource (rows : Rows ι) (v : ι) : Prop := ∀ u, ¬ Positive rows u v

theorem reachable_from_source {rows : Rows ι} [Finite ι]
    (hfixed : ∀ x, net rows x ≠ x) (hface : ∀ w, ZeroFaceFixed rows w) (w : ι) :
    ∃ s, PositiveSource rows s ∧ Reaches rows s w := by
  classical
  let inst : IsStrictOrder ι (TransGen (Positive rows)) :=
    { irrefl := positive_acyclic hfixed hface }
  have hwf : WellFounded (TransGen (Positive rows)) :=
    Set.wellFoundedOn_univ.mp (@Set.Finite.wellFoundedOn _ _ inst _ Set.finite_univ)
  refine hwf.induction (C := fun x => ∃ s, PositiveSource rows s ∧ Reaches rows s x) w ?_
  intro x ih
  by_cases hs : PositiveSource rows x
  · exact ⟨x, hs, .refl⟩
  · have hp : ∃ u, Positive rows u x := by simpa [PositiveSource] using hs
    obtain ⟨u, hu⟩ := hp
    obtain ⟨s, hsource, hpath⟩ := ih u (.single hu)
    exact ⟨s, hsource, hpath.tail hu⟩

/-- If rows are nonempty, a positive source has a negative incoming edge.
That edge's other endpoint must descend from a different positive source. -/
theorem two_positive_sources {rows : Rows ι} [Finite ι] [Nonempty ι]
    (hfixed : ∀ x, net rows x ≠ x) (hface : ∀ w, ZeroFaceFixed rows w)
    (hloc : NoLocalNegativeWalk (net rows)) (hrows : ∀ i, rows i ≠ []) :
    ∃ s t, PositiveSource rows s ∧ PositiveSource rows t ∧ s ≠ t := by
  obtain ⟨w⟩ := ‹Nonempty ι›
  obtain ⟨s, hs, _⟩ := reachable_from_source hfixed hface w
  obtain ⟨⟨u, p⟩, hlit⟩ := (rows s).exists_mem_of_ne_nil (hrows s)
  have hneg : Negative rows u s := by
    cases p with
    | false => exact hlit
    | true => exact (hs u hlit).elim
  obtain ⟨t, ht, path⟩ := reachable_from_source hfixed hface u
  refine ⟨s, t, hs, ht, ?_⟩
  rintro rfl
  exact no_common_descendant hfixed (hface u) hloc hneg .refl path

end AndNetSubstitution.DescendantCones
