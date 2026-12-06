import Mathlib

/-!
# Foundational Structural Dimension Theory
The eight axiom groups are represented by nontrivial equivalence relations,
the exact finite-probe transform and (for the infinity theorem) unbounded refinement.
All instance assumptions below are explicit; there are no added logical axioms.
Coverage: F1–F13, including the exact logarithmic finite-universality
bound and universal emergence of canonical vector-profile geometries.
F6 uses direct pair-sum saturation of the refinement-staircase coordinate
frames, not an assumption of the general finite SDT stabilization theorem.
The finite local-pattern lemmas use Lean kernel reduction.
-/
namespace FSDT
universe u v
noncomputable section
open Classical

/-- Each form has primitive positions and an admissibility predicate for separations. -/
structure Form (P : Type u) where
  adm : Setoid P → Prop
  proper : ∀ s, adm s → ∃ x y, ¬ s.r x y

abbrev Sep {P : Type u} (X : Form P) := {s : Setoid P // X.adm s}

def E {P : Type u} {X : Form P} (s : Sep X) (x y : P) : Prop := s.val.r x y

theorem separation_identity {P : Type u} (X : Form P) (s t : Sep X) :
    s = t ↔ ∀ x y, E s x y ↔ E t x y := by
  constructor
  · rintro rfl; simp
  · intro h
    apply Subtype.ext
    exact Setoid.ext h

def count {P : Type u} (s : Setoid P) (U : Finset P) : ℕ :=
  (U.image (Quotient.mk s)).card

def probeRel {P : Type u} (X : Form P) (U : Finset P) : Setoid (Sep X) :=
  Setoid.ker (fun s : Sep X => count s.val U)

def D {P : Type u} (X : Form P) (k : ℕ) : Form (Sep X) where
  adm r := (∃ U : Finset P, 2 ≤ U.card ∧ U.card ≤ k ∧ r = probeRel X U) ∧
    ∃ s t, ¬ r.r s t
  proper _ h := h.2

def Binary {P : Type u} (r : Setoid P) : Prop :=
  ∃ a b : P, ¬ r.r a b ∧ ∀ x, r.r x a ∨ r.r x b

def BinaryForm {P : Type u} (X : Form P) : Prop := ∀ s : Sep X, Binary s.val

theorem binary_parity {P : Type u} {r : Setoid P} (h : Binary r) (x y z : P) :
    r.r x z ↔ (r.r x y ↔ r.r y z) := by
  obtain ⟨a,b,hab,hcover⟩ := h
  have rel : ∀ u v : P, r.r u v ↔ (r.r u a ↔ r.r v a) := by
    intro u v
    constructor
    · intro huv
      constructor
      · exact fun hua => r.trans (r.symm huv) hua
      · exact fun hva => r.trans huv hva
    · intro huv
      rcases hcover u with hu | hu
      · exact r.trans hu (r.symm (huv.mp hu))
      · rcases hcover v with hv | hv
        · exact False.elim (hab (r.trans (r.symm (huv.mpr hv)) hu))
        · exact r.trans hu (r.symm hv)
  rw [rel x z, rel x y, rel y z]
  tauto

theorem count_pair {P : Type u} (r : Setoid P) {x y : P} (hxy : x ≠ y) :
    count r {x,y} = if r.r x y then 1 else 2 := by
  classical
  by_cases h : r.r x y
  · have he : Quotient.mk r x = Quotient.mk r y := Quotient.sound h
    simp [count, h, he]
  · have he : Quotient.mk r x ≠ Quotient.mk r y := fun e => h (Quotient.exact e)
    simp [count, h, he]

theorem pair_rel {P : Type u} (X : Form P) {x y : P} (hxy : x ≠ y)
    (s t : Sep X) :
    (probeRel X {x,y}).r s t ↔ (E s x y ↔ E t x y) := by
  change count s.val {x,y} = count t.val {x,y} ↔ _
  rw [count_pair _ hxy, count_pair _ hxy]
  unfold E
  by_cases hs : s.val.r x y <;> by_cases ht : t.val.r x y <;> simp [hs,ht]

theorem F3_binary_separated {P : Type u} (X : Form P) {k : ℕ}
    (hk : 2 ≤ k) (s t : Sep X) (hst : s ≠ t) :
    ∃ r : Sep (D X k), Binary r.val ∧ ¬ E r s t := by
  classical
  have hdist : ∃ x y, ¬ (E s x y ↔ E t x y) := by
    by_contra h
    push_neg at h
    exact hst ((separation_identity X s t).mpr h)
  obtain ⟨x,y,h⟩ := hdist
  have hxy : x ≠ y := by
    rintro rfl
    exact h (iff_of_true (s.val.refl x) (t.val.refl x))
  let r := probeRel X {x,y}
  have hn : ¬ r.r s t := fun e => h ((pair_rel X hxy s t).mp e)
  have hc : ({x,y} : Finset P).card = 2 := Finset.card_pair hxy
  have hr : (D X k).adm r := ⟨⟨{x,y}, by omega, by omega, rfl⟩, ⟨s,t,hn⟩⟩
  refine ⟨⟨r,hr⟩, ⟨s,t,hn,?_⟩, hn⟩
  intro w
  change r.r w s ∨ r.r w t
  have hs := pair_rel X hxy w s
  have ht := pair_rel X hxy w t
  change (probeRel X {x,y}).r w s ↔ _ at hs
  change (probeRel X {x,y}).r w t ↔ _ at ht
  change (probeRel X {x,y}).r w s ∨ (probeRel X {x,y}).r w t
  tauto

theorem F3_identity {P : Type u} (X : Form P) {k : ℕ} (hk : 2 ≤ k)
    (s t : Sep X) : s = t ↔ ∀ r : Sep (D X k), E r s t := by
  constructor
  · rintro rfl r; exact r.val.refl s
  · intro h
    by_contra hn
    obtain ⟨r,_,hr⟩ := F3_binary_separated X hk s t hn
    exact hr (h r)

/-- A distinction profile: the indistinguishability predicate indexed by separations. -/
abbrev Code {P : Type u} (X : Form P) := Sep X → Prop

def profile {P : Type u} (X : Form P) (x y : P) : Code X := fun s => E s x y

def zeroCode {P : Type u} (X : Form P) : Code X := fun _ => True

def Tri {P : Type u} (X : Form P) (A B C : Code X) : Prop :=
  ∃ x y z : P, profile X x y = A ∧ profile X y z = B ∧ profile X x z = C

def Realized {P : Type u} (X : Form P) (A : Code X) : Prop :=
  ∃ x y : P, profile X x y = A

theorem profile_refl {P : Type u} (X : Form P) (x : P) :
    profile X x x = zeroCode X := by
  funext s
  exact propext (iff_true_intro (s.val.refl x))

theorem profile_symm {P : Type u} (X : Form P) (x y : P) :
    profile X x y = profile X y x := by
  funext s
  exact propext ⟨s.val.symm,s.val.symm⟩

theorem F7_identity {P : Type u} {X : Form P} {A : Code X} (h : Realized X A) :
    Tri X A (zeroCode X) A := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨x,y,y,h,profile_refl X y,h⟩

theorem F7_inverse {P : Type u} {X : Form P} {A : Code X} (h : Realized X A) :
    Tri X A A (zeroCode X) := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨x,y,x,h,(profile_symm X y x).trans h,profile_refl X x⟩

theorem F7_commutative {P : Type u} {X : Form P} {A B C : Code X} :
    Tri X A B C ↔ Tri X B A C := by
  constructor <;> rintro ⟨x,y,z,hx,hy,hz⟩ <;>
    exact ⟨z,y,x,(profile_symm X z y).trans hy,(profile_symm X y x).trans hx,
      (profile_symm X z x).trans hz⟩

theorem F11_shadow {P : Type u} {X : Form P} {A B C : Code X}
    (h : Tri X A B C) (s : Sep X) (hs : Binary s.val) :
    C s ↔ (A s ↔ B s) := by
  obtain ⟨x,y,z,rfl,rfl,rfl⟩ := h
  exact binary_parity hs x y z

theorem F7_deterministic {P : Type u} {X : Form P} (hX : BinaryForm X)
    {A B C C' : Code X} (h : Tri X A B C) (h' : Tri X A B C') : C = C' := by
  funext s
  exact propext ((F11_shadow h s (hX s)).trans (F11_shadow h' s (hX s)).symm)

theorem F7_associative {P : Type u} {X : Form P} (hX : BinaryForm X)
    {A B C U V L R : Code X} (h₁ : Tri X A B U) (h₂ : Tri X U C L)
    (h₃ : Tri X B C V) (h₄ : Tri X A V R) : L = R := by
  funext s
  have h1 := F11_shadow h₁ s (hX s)
  have h2 := F11_shadow h₂ s (hX s)
  have h3 := F11_shadow h₃ s (hX s)
  have h4 := F11_shadow h₄ s (hX s)
  apply propext
  tauto

theorem F11_diagonal {P : Type u} (X : Form P) {k : ℕ} (hk : 2 ≤ k)
    {A C : Code (D X k)} (h : Tri (D X k) A A C) : C = zeroCode (D X k) := by
  obtain ⟨x,y,z,hx,hy,hz⟩ := h
  have he : x = z := by
    by_contra hn
    obtain ⟨s,hs,hd⟩ := F3_binary_separated X hk x z hn
    have hpar := F11_shadow (show Tri (D X k) A A C from ⟨x,y,z,hx,hy,hz⟩) s hs
    have hC : C s := hpar.mpr Iff.rfl
    exact hd (by rw [← hz] at hC; exact hC)
  subst z
  rw [← hz,profile_refl]


/-- The probe law is extensional: trivial probes and duplicate probes do not change profiles. -/
theorem profile_eq_iff_probes {P : Type u} (X : Form P) (k : ℕ)
    (a b c d : Sep X) :
    profile (D X k) a b = profile (D X k) c d ↔
    ∀ U : Finset P, 2 ≤ U.card → U.card ≤ k →
      (count a.val U = count b.val U ↔ count c.val U = count d.val U) := by
  constructor
  · intro h U hlo hhi
    by_cases hn : ∃ s t : Sep X, count s.val U ≠ count t.val U
    · let r : Sep (D X k) := ⟨probeRel X U, ⟨⟨U,hlo,hhi,rfl⟩,hn⟩⟩
      have he := congrFun h r
      exact Iff.of_eq he
    · push_neg at hn
      exact iff_of_true (hn a b) (hn c d)
  · intro h
    funext r
    obtain ⟨⟨U,hlo,hhi,hr⟩,_⟩ := r.property
    apply propext
    change r.val.r a b ↔ r.val.r c d
    rw [hr]
    exact h U hlo hhi

abbrev LocalKind := Fin 5

def kindObs : LocalKind → Fin 4 → ℕ :=
  ![![1,1,1,1], ![1,2,2,2], ![2,1,2,2], ![2,2,1,2], ![2,2,2,3]]

def localObs {P : Type u} (r : Setoid P) (x y z : P) : Fin 4 → ℕ :=
  ![count r {x,y}, count r {x,z}, count r {y,z}, count r {x,y,z}]

def flags (a b : Fin 4 → ℕ) : Fin 4 → Bool := fun i => decide (a i = b i)

def key (a b : LocalKind) : Fin 4 → Bool := flags (kindObs a) (kindObs b)

/-- The finite five-pattern rigidity lemma, checked by kernel reduction. -/
theorem local_comp :
    ∀ a b c a' b' c' : LocalKind,
      key a b = key a' b' → key b c = key b' c' → key a c = key a' c' := by
  decide

theorem local_count {P : Type u} (r : Setoid P) (x y z : P) :
    ∃ p : LocalKind, localObs r x y z = kindObs p := by
  classical
  let a := Quotient.mk r x
  let b := Quotient.mk r y
  let c := Quotient.mk r z
  have h : localObs r x y z =
      ![({a,b} : Finset (Quotient r)).card, ({a,c} : Finset (Quotient r)).card,
        ({b,c} : Finset (Quotient r)).card, ({a,b,c} : Finset (Quotient r)).card] := by
    funext i
    fin_cases i <;> simp [localObs,count,a,b,c]
  rw [h]
  by_cases hab : a = b
  · by_cases hac : a = c
    · refine ⟨0, ?_⟩
      funext i
      fin_cases i <;> simp [kindObs, ← hab, ← hac]
    · refine ⟨1, ?_⟩
      funext i
      fin_cases i <;> simp [kindObs, ← hab, hac]
  · by_cases hac : a = c
    · refine ⟨2, ?_⟩
      funext i
      fin_cases i <;> simp [kindObs, ← hac, hab, Ne.symm hab]
    · by_cases hbc : b = c
      · refine ⟨3, ?_⟩
        funext i
        fin_cases i <;> simp [kindObs, ← hbc, hab]
      · refine ⟨4, ?_⟩
        funext i
        fin_cases i <;> simp [kindObs,hab,hac,hbc]

theorem flags_of_probes {P : Type u} (X : Form P) {k : ℕ}
    (hk : 3 ≤ k) {x y z : P} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {a b a' b' : Sep X}
    (h : profile (D X k) a b = profile (D X k) a' b') :
    flags (localObs a.val x y z) (localObs b.val x y z) =
      flags (localObs a'.val x y z) (localObs b'.val x y z) := by
  have hp := (profile_eq_iff_probes X k a b a' b').mp h
  have h1 := hp {x,y} (by simp [hxy]) (by simp [hxy]; omega)
  have h2 := hp {x,z} (by simp [hxz]) (by simp [hxz]; omega)
  have h3 := hp {y,z} (by simp [hyz]) (by simp [hyz]; omega)
  have h4 := hp {x,y,z} (by simp [hxy,hxz,hyz]) (by simp [hxy,hxz,hyz]; omega)
  funext i
  fin_cases i <;> simp [flags,localObs,h1,h2,h3,h4] <;> rfl

theorem F12_deterministic {P : Type u} (X : Form P) {k : ℕ}
    (hk : k ≤ 3) {A B C C' : Code (D X k)}
    (h : Tri (D X k) A B C) (h' : Tri (D X k) A B C') : C = C' := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := h
  obtain ⟨a',b',c',ha',hb',hc'⟩ := h'
  rw [← hc, ← hc']
  apply (profile_eq_iff_probes X k a c a' c').mpr
  intro U hlo hhi
  have eqA := ha.trans ha'.symm
  have eqB := hb.trans hb'.symm
  rcases (show U.card = 2 ∨ U.card = 3 by omega) with hU | hU
  · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hU
    have h1 := (profile_eq_iff_probes X k a b a' b').mp eqA {x,y} hlo hhi
    have h2 := (profile_eq_iff_probes X k b c b' c').mp eqB {x,y} hlo hhi
    simp only [count_pair _ hxy] at h1 h2 ⊢
    by_cases h1a : a.val.r x y <;> by_cases h1b : b.val.r x y <;>
      by_cases h1c : c.val.r x y <;> by_cases h2a : a'.val.r x y <;>
      by_cases h2b : b'.val.r x y <;> by_cases h2c : c'.val.r x y <;>
      simp_all
  · obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hU
    have hk3 : 3 ≤ k := by omega
    have h1 := flags_of_probes X hk3 hxy hxz hyz eqA
    have h2 := flags_of_probes X hk3 hxy hxz hyz eqB
    obtain ⟨p,hp⟩ := local_count a.val x y z
    obtain ⟨q,hq⟩ := local_count b.val x y z
    obtain ⟨r,hr⟩ := local_count c.val x y z
    obtain ⟨p',hp'⟩ := local_count a'.val x y z
    obtain ⟨q',hq'⟩ := local_count b'.val x y z
    obtain ⟨r',hr'⟩ := local_count c'.val x y z
    rw [hp,hq,hp',hq'] at h1
    rw [hq,hr,hq',hr'] at h2
    have H := local_comp p q r p' q' r' h1 h2
    change flags (kindObs p) (kindObs r) = flags (kindObs p') (kindObs r') at H
    rw [← hp, ← hr, ← hp', ← hr'] at H
    have hh := congrFun H (3 : Fin 4)
    simp [flags,localObs] at hh
    by_cases e : count a.val {x,y,z} = count c.val {x,y,z} <;>
      by_cases e' : count a'.val {x,y,z} = count c'.val {x,y,z} <;> simp_all


/-- A kernel relation counts exactly the distinct images of a probe. -/
theorem count_ker {P : Type u} {Q : Type v} [DecidableEq Q] (f : P → Q) (U : Finset P) :
    count (Setoid.ker f) U = (U.image f).card := by
  classical
  let g : Quotient (Setoid.ker f) → Q := Quotient.lift f (fun _ _ h => h)
  have hginj : Function.Injective g := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro hxy
        exact Quotient.sound hxy
  let A : Finset (Quotient (Setoid.ker f)) :=
    @Finset.image _ _ (@Quotient.decidableEq P (Setoid.ker f)
      (fun a b => Classical.propDecidable ((Setoid.ker f).r a b))) (Quotient.mk (Setoid.ker f)) U
  change A.card = (U.image f).card
  calc
    A.card = (A.image g).card := (Finset.card_image_of_injective _ hginj).symm
    _ = (U.image f).card := by
      congr 1
      ext z
      simp only [A, Finset.mem_image]
      constructor
      · rintro ⟨q,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨x,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨Quotient.mk _ x,⟨x,hx,rfl⟩,rfl⟩

def witnessLabel : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,0,1,1], ![0,0,1,2], ![0,1,2,3], ![0,1,2,2]]

def witnessForm : Form (Fin 4) where
  adm r := ∃ i : Fin 4, r = Setoid.ker (witnessLabel i)
  proper r h := by
    obtain ⟨i,rfl⟩ := h
    refine ⟨0,2,?_⟩
    change witnessLabel i 0 ≠ witnessLabel i 2
    fin_cases i <;> decide

def witnessSep (i : Fin 4) : Sep witnessForm :=
  ⟨Setoid.ker (witnessLabel i),⟨i,rfl⟩⟩

theorem witness_B_counts : ∀ U : Finset (Fin 4),
    ((U.image (witnessLabel 1)).card = (U.image (witnessLabel 2)).card ↔
    (U.image (witnessLabel 0)).card = (U.image (witnessLabel 3)).card) := by
  decide

theorem witness_B (k : ℕ) :
    profile (D witnessForm k) (witnessSep 1) (witnessSep 2) =
    profile (D witnessForm k) (witnessSep 0) (witnessSep 3) := by
  apply (profile_eq_iff_probes _ _ _ _ _ _).mpr
  intro U _ _
  simp only [witnessSep,count_ker]
  exact witness_B_counts U

theorem witness_C_ne (k : ℕ) (hk : 4 ≤ k) :
    profile (D witnessForm k) (witnessSep 0) (witnessSep 2) ≠
    profile (D witnessForm k) (witnessSep 1) (witnessSep 3) := by
  intro h
  have hcontra := (profile_eq_iff_probes _ _ _ _ _ _).mp h
    (Finset.univ : Finset (Fin 4)) (by decide) (by simpa using hk)
  simp only [witnessSep,count_ker] at hcontra
  have h02 : ((Finset.univ : Finset (Fin 4)).image (witnessLabel 0)).card ≠
      ((Finset.univ : Finset (Fin 4)).image (witnessLabel 2)).card := by decide
  have h13 : ((Finset.univ : Finset (Fin 4)).image (witnessLabel 1)).card =
      ((Finset.univ : Finset (Fin 4)).image (witnessLabel 3)).card := by decide
  exact h02 (hcontra.mpr h13)

/-- The exact branching threshold witness works for every arity at least four. -/
theorem F13_branching (k : ℕ) (hk : 4 ≤ k) :
    ∃ A B C C' : Code (D witnessForm k),
      Tri (D witnessForm k) A B C ∧ Tri (D witnessForm k) A B C' ∧ C ≠ C' := by
  refine ⟨profile _ (witnessSep 0) (witnessSep 1),
    profile _ (witnessSep 1) (witnessSep 2),
    profile _ (witnessSep 0) (witnessSep 2),
    profile _ (witnessSep 1) (witnessSep 3), ?_, ?_, witness_C_ne k hk⟩
  · exact ⟨witnessSep 0,witnessSep 1,witnessSep 2,rfl,rfl,rfl⟩
  · exact ⟨witnessSep 1,witnessSep 0,witnessSep 3,profile_symm _ _ _,(witness_B k).symm,rfl⟩

/-- Axiom VIII on its witness form. -/
def StrictRefines {P : Type u} {X : Form P} (t s : Sep X) : Prop :=
  (∀ x y, E t x y → E s x y) ∧ ∃ x y, E s x y ∧ ¬ E t x y

def Unbounded {P : Type u} (X : Form P) : Prop :=
  Nonempty (Sep X) ∧ ∀ s : Sep X, ∃ t : Sep X, StrictRefines t s

theorem strict_irrefl {P : Type u} {X : Form P} (s : Sep X) :
    ¬ StrictRefines s s := by
  rintro ⟨_,x,y,h,hn⟩
  exact hn h

theorem strict_trans {P : Type u} {X : Form P} {r t s : Sep X}
    (h : StrictRefines r t) (h' : StrictRefines t s) :
    StrictRefines r s := by
  refine ⟨fun x y hr => h'.1 x y (h.1 x y hr),?_⟩
  obtain ⟨x,y,hs,hn⟩ := h'.2
  exact ⟨x,y,hs,fun hr => hn (h.1 x y hr)⟩

/-- Build a strict refinement chain of arbitrary depth. -/
theorem refinement_chain {P : Type u} (X : Form P) (h : Unbounded X) :
    ∃ f : ℕ → Sep X, ∀ i j, i < j → StrictRefines (f j) (f i) := by
  let next : Sep X → Sep X := fun s => Classical.choose (h.2 s)
  let f : ℕ → Sep X := fun n => Nat.rec (Classical.choice h.1) (fun _ s => next s) n
  have hstep (n : ℕ) : StrictRefines (f (n+1)) (f n) :=
    Classical.choose_spec (h.2 (f n))
  refine ⟨f,?_⟩
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst i; exact hstep j
    · exact strict_trans (hstep j) (ih (by omega))

theorem finite_separations {P : Type u} [Finite P] (X : Form P) : Finite (Sep X) := by
  apply Finite.of_injective (fun s : Sep X => s.val.r)
  intro s t h
  apply (separation_identity X s t).mpr
  intro x y
  change s.val.r x y ↔ t.val.r x y
  change s.val.r = t.val.r at h
  exact Iff.of_eq (congrFun (congrFun h x) y)

theorem F2_infinity {P : Type u} (X : Form P) (h : Unbounded X) :
    Infinite P ∧ Infinite (Sep X) := by
  obtain ⟨f,hf⟩ := refinement_chain X h
  have fi : Function.Injective f := by
    intro a b hab
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have H := hf a b hlt
      rw [hab] at H
      exact strict_irrefl _ H
    · have H := hf b a hgt
      rw [hab] at H
      exact strict_irrefl _ H
  have inf : Infinite (Sep X) := Infinite.of_injective f fi
  refine ⟨?_,inf⟩
  by_contra hn
  haveI : Finite P := not_infinite_iff_finite.mp hn
  exact inf.not_finite (finite_separations X)

theorem F4_persistence {P : Type u} (X : Form P) {k : ℕ} (hk : 2 ≤ k)
    (h : Infinite (Sep X)) : Infinite (Sep X) ∧ Infinite (Sep (D X k)) := by
  refine ⟨h,?_⟩
  letI := h
  by_contra hn
  haveI : Finite (Sep (D X k)) := not_infinite_iff_finite.mp hn
  let anchor : Sep X := Classical.choice (inferInstance : Nonempty (Sep X))
  let f : Sep X → ({r : Sep (D X k) // Binary r.val} → Prop) :=
    fun s r => E r.val s anchor
  have hi : Function.Injective f := by
    intro s t he
    by_contra hst
    obtain ⟨r,hr,hd⟩ := F3_binary_separated X hk s t hst
    have hh : E r s anchor ↔ E r t anchor := Iff.of_eq (congrFun he ⟨r,hr⟩)
    have hpar := binary_parity hr s anchor t
    exact hd (hpar.mpr (hh.trans ⟨r.val.symm,r.val.symm⟩))
  exact h.not_finite (Finite.of_injective f hi)

/-- Dense threshold example for F10. -/
def threshold (q : ℚ) : Setoid ℚ where
  r x y := x = y ∨ (q ≤ x ∧ q ≤ y)
  iseqv := ⟨fun x => Or.inl rfl,
    fun {x y} h => by rcases h with h | ⟨hx,hy⟩; exact Or.inl h.symm; exact Or.inr ⟨hy,hx⟩,
    fun {x y z} h h' => by
      rcases h with rfl | ⟨hx,hy⟩
      · exact h'
      · rcases h' with rfl | ⟨_,hz⟩
        · exact Or.inr ⟨hx,hy⟩
        · exact Or.inr ⟨hx,hz⟩⟩

def denseForm : Form ℚ where
  adm r := ∃ q : ℚ, r = threshold q
  proper r h := by
    obtain ⟨q,rfl⟩ := h
    refine ⟨q-1,q,?_⟩
    change ¬ (q-1 = q ∨ (q ≤ q-1 ∧ q ≤ q))
    rintro (he | ⟨he,_⟩) <;> linarith

def denseSep (q : ℚ) : Sep denseForm := ⟨threshold q,⟨q,rfl⟩⟩

theorem threshold_refine {q t : ℚ} (h : q < t) :
    StrictRefines (denseSep t) (denseSep q) := by
  constructor
  · intro x y he
    change x = y ∨ (t ≤ x ∧ t ≤ y) at he
    change x = y ∨ (q ≤ x ∧ q ≤ y)
    exact he.imp id (fun hh => ⟨le_trans h.le hh.1,le_trans h.le hh.2⟩)
  · refine ⟨q,t,?_,?_⟩
    · exact Or.inr ⟨le_rfl,h.le⟩
    · change ¬ (q = t ∨ (t ≤ q ∧ t ≤ t))
      rintro (he | ⟨he,_⟩) <;> linarith

theorem denseSep_surj : Function.Surjective denseSep := by
  intro s
  obtain ⟨q,hq⟩ := s.property
  exact ⟨q,Subtype.ext hq.symm⟩

theorem dense_unbounded : Unbounded denseForm := by
  refine ⟨⟨denseSep 0⟩,?_⟩
  intro s
  obtain ⟨q,rfl⟩ := denseSep_surj s
  exact ⟨denseSep (q+1),threshold_refine (by linarith)⟩

theorem F10_dense_refinement :
    Unbounded denseForm ∧
      ∀ s t : Sep denseForm, StrictRefines t s →
        ∃ u : Sep denseForm, StrictRefines u s ∧ StrictRefines t u := by
  refine ⟨dense_unbounded,?_⟩
  intro s t h
  obtain ⟨q,rfl⟩ := denseSep_surj s
  obtain ⟨r,rfl⟩ := denseSep_surj t
  have hqr : q < r := by
    by_contra hn
    have hrq : r ≤ q := le_of_not_gt hn
    obtain ⟨x,y,he,hne⟩ := h.2
    change x = y ∨ (q ≤ x ∧ q ≤ y) at he
    exact hne (he.imp id (fun hh => ⟨le_trans hrq hh.1,le_trans hrq hh.2⟩))
  refine ⟨denseSep ((q+r)/2),threshold_refine (by linarith),threshold_refine (by linarith)⟩


/-- Realized profiles are represented by binary distinction bits. -/
def bits {P : Type u} {X : Form P} (A : Code X) : Sep X → ZMod 2 :=
  fun s => if A s then 0 else 1

theorem bits_inj {P : Type u} (X : Form P) : Function.Injective (@bits P X) := by
  intro a b h
  funext s
  have H := congrFun h s
  unfold bits at H
  apply propext
  by_cases ha : a s <;> by_cases hb : b s <;> simp_all

theorem bits_zero {P : Type u} (X : Form P) : bits (zeroCode X) = 0 := by
  funext s
  simp [bits,zeroCode]

theorem bit_add {P : Type u} {X : Form P} (hX : BinaryForm X)
    {A B C : Code X} (h : Tri X A B C) : bits C = bits A + bits B := by
  funext s
  have hp := F11_shadow h s (hX s)
  change (if C s then 0 else 1) =
    (if A s then (0 : ZMod 2) else 1) + (if B s then 0 else 1)
  by_cases ha : A s <;> by_cases hb : B s <;> simp_all <;> decide

def CompositionComplete {P : Type u} (X : Form P) : Prop :=
  ∀ A B : Code X, Realized X A → Realized X B → ∃ C, Tri X A B C

/-- F8: actual submodule of the coordinate module, not merely an axiomatized group. -/
def F8_space {P : Type u} (X : Form P) (p : P)
    (hX : BinaryForm X) (hc : CompositionComplete X) :
    Submodule (ZMod 2) (Sep X → ZMod 2) where
  carrier := {v | ∃ x y : P, bits (profile X x y) = v}
  zero_mem' := ⟨p,p,by rw [profile_refl,bits_zero]⟩
  add_mem' := by
    rintro a b ⟨x,y,rfl⟩ ⟨z,w,rfl⟩
    obtain ⟨C,hC⟩ := hc (profile X x y) (profile X z w) ⟨x,y,rfl⟩ ⟨z,w,rfl⟩
    have hadd := bit_add hX hC
    obtain ⟨u,v,t,_,_,ht⟩ := hC
    exact ⟨u,t,(congrArg bits ht).trans hadd⟩
  smul_mem' := by
    intro c a ha
    have H : c = 0 ∨ c = 1 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases H with rfl | rfl
    · refine ⟨p,p,?_⟩
      rw [profile_refl,bits_zero,zero_smul]
    · simpa using ha

def F8_character {P : Type u} (X : Form P) (p : P)
    (hX : BinaryForm X) (hc : CompositionComplete X) (s : Sep X) :
    F8_space X p hX hc →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj s).comp (F8_space X p hX hc).subtype

theorem F8_character_nonzero {P : Type u} (X : Form P) (p : P)
    (hX : BinaryForm X) (hc : CompositionComplete X) (s : Sep X) :
    F8_character X p hX hc s ≠ 0 := by
  obtain ⟨x,y,hn⟩ := X.proper s.val s.property
  intro h
  let v : F8_space X p hX hc := ⟨bits (profile X x y),⟨x,y,rfl⟩⟩
  have H := DFunLike.congr_fun h v
  change (if s.val.r x y then (0 : ZMod 2) else 1) = 0 at H
  simp [hn] at H

theorem F8_character_injective {P : Type u} (X : Form P) (p : P)
    (hX : BinaryForm X) (hc : CompositionComplete X) :
    Function.Injective (F8_character X p hX hc) := by
  intro s t h
  apply (separation_identity X s t).mpr
  intro x y
  let v : F8_space X p hX hc := ⟨bits (profile X x y),⟨x,y,rfl⟩⟩
  have H := DFunLike.congr_fun h v
  change (if E s x y then (0 : ZMod 2) else 1) =
    (if E t x y then (0 : ZMod 2) else 1) at H
  by_cases hs : E s x y <;> by_cases ht : E t x y <;> simp_all


/-- F5: the full nested staircase is present at every immediate successor. -/
theorem F5_staircase {P : Type u} (X : Form P) (hX : Unbounded X)
    {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    ∃ p : Fin (r+2) → Sep X, Function.Injective p ∧
    ∃ q : Fin (r+1) → Sep (D X k), Function.Injective q ∧
    (∀ j, Binary (q j).val) ∧
    ∀ (j : Fin (r+1)) (i t : Fin (r+2)),
      E (q j) (p i) (p t) ↔ (i.val ≤ j.val ↔ t.val ≤ j.val) := by
  obtain ⟨f,hf⟩ := refinement_chain X hX
  let p : Fin (r+2) → Sep X := fun i => f i.val
  have pinj : Function.Injective p := by
    intro a b hab
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hg
    · have H := hf a.val b.val hl
      change f a.val = f b.val at hab
      rw [hab] at H
      exact strict_irrefl _ H
    · have H := hf b.val a.val hg
      change f a.val = f b.val at hab
      rw [hab] at H
      exact strict_irrefl _ H
  have hw (j : Fin (r+1)) : ∃ x y : P, E (f j.val) x y ∧ ¬ E (f (j.val+1)) x y :=
    (hf j.val (j.val+1) (by omega)).2
  choose x y hs hd using hw
  have hxy (j : Fin (r+1)) : x j ≠ y j := by
    intro he
    exact hd j (he ▸ (f (j.val+1)).val.refl (x j))
  have step (j : Fin (r+1)) (i : ℕ) :
      E (f i) (x j) (y j) ↔ i ≤ j.val := by
    constructor
    · intro hi
      by_contra hn
      have hj : j.val+1 ≤ i := by omega
      apply hd j
      rcases lt_or_eq_of_le hj with hlt | he
      · exact (hf _ _ hlt).1 _ _ hi
      · simpa [he] using hi
    · intro hi
      rcases lt_or_eq_of_le hi with hlt | he
      · exact (hf _ _ hlt).1 _ _ (hs j)
      · simpa [he] using hs j
  let rel (j : Fin (r+1)) := probeRel X {x j,y j}
  have hdist (j : Fin (r+1)) : ¬ (rel j).r (f j.val) (f (j.val+1)) := by
    intro he
    exact hd j ((pair_rel X (hxy j) _ _).mp he |>.mp (hs j))
  have hadm (j : Fin (r+1)) : (D X k).adm (rel j) := by
    have hcard : ({x j,y j} : Finset P).card = 2 := Finset.card_pair (hxy j)
    exact ⟨⟨_,by omega,by omega,rfl⟩,⟨_,_,hdist j⟩⟩
  let q : Fin (r+1) → Sep (D X k) := fun j => ⟨rel j,hadm j⟩
  have e (j : Fin (r+1)) (i t : Fin (r+2)) :
      E (q j) (p i) (p t) ↔ (i.val ≤ j.val ↔ t.val ≤ j.val) := by
    change (rel j).r (f i.val) (f t.val) ↔ _
    rw [pair_rel X (hxy j), step j, step j]
  refine ⟨p,pinj,q,?_,?_,e⟩
  · intro a b hab
    apply Fin.ext
    by_contra hn
    have aux (a b : Fin (r+1)) (hlt : a.val < b.val) (he : q a = q b) : False := by
      let i : Fin (r+2) := ⟨0,by omega⟩
      let t : Fin (r+2) := ⟨a.val+1,by omega⟩
      have H1 := e a i t
      have H2 := e b i t
      have hyes : E (q b) (p i) (p t) := H2.mpr (by dsimp [i,t]; omega)
      rw [← he] at hyes
      have hf := H1.mp hyes
      dsimp [i,t] at hf
      omega
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact aux a b hlt hab
    · exact aux b a hgt hab.symm
  · intro j
    refine ⟨f j.val,f (j.val+1),hdist j,?_⟩
    intro w
    change (rel j).r w (f j.val) ∨ (rel j).r w (f (j.val+1))
    rw [pair_rel X (hxy j),pair_rel X (hxy j)]
    tauto


/-- External block presentation of an equivalence relation. -/
def block {P : Type u} (s : Setoid P) (x : P) : Set P := {y | s.r x y}

theorem block_eq_iff {P : Type u} (s : Setoid P) (x y : P) :
    block s x = block s y ↔ s.r x y := by
  constructor
  · intro h
    have hy : y ∈ block s y := s.refl y
    rw [← h] at hy
    exact hy
  · intro h
    ext z
    exact ⟨fun h' => s.trans (s.symm h) h', fun h' => s.trans h h'⟩

/-- The external partition object, for comparing with original SDT only. -/
@[ext] structure Part (P : Type u) where
  blocks : Set (Set P)
  nonempty_blocks : ∀ B ∈ blocks, B.Nonempty
  unique_block : ∀ x : P, ∃! B, B ∈ blocks ∧ x ∈ B

def toPart {P : Type u} (r : Setoid P) : Part P where
  blocks := Set.range (block r)
  nonempty_blocks := by
    rintro B ⟨x,rfl⟩
    exact ⟨x,r.refl x⟩
  unique_block := by
    intro x
    refine ⟨block r x,⟨⟨x,rfl⟩,r.refl x⟩,?_⟩
    rintro B ⟨⟨y,rfl⟩,hy⟩
    exact (block_eq_iff r y x).mpr hy

def toRel {P : Type u} (p : Part P) : Setoid P where
  r x y := ∃ B ∈ p.blocks, x ∈ B ∧ y ∈ B
  iseqv := by
    constructor
    · intro x
      obtain ⟨B,⟨hB,hx⟩,_⟩ := p.unique_block x
      exact ⟨B,hB,hx,hx⟩
    · rintro x y ⟨B,hB,hx,hy⟩
      exact ⟨B,hB,hy,hx⟩
    · rintro x y z ⟨A,hA,hx,hy⟩ ⟨B,hB,hy',hz⟩
      obtain ⟨C,_,hC⟩ := p.unique_block y
      have hab : A = B := (hC A ⟨hA,hy⟩).trans (hC B ⟨hB,hy'⟩).symm
      rw [← hab] at hz
      exact ⟨A,hA,hx,hz⟩

theorem toRel_toPart {P : Type u} (r : Setoid P) : toRel (toPart r) = r := by
  apply Setoid.ext
  intro x y
  constructor
  · rintro ⟨B,⟨z,rfl⟩,hx,hy⟩
    exact r.trans (r.symm hx) hy
  · intro h
    exact ⟨block r x,⟨x,rfl⟩,r.refl x,h⟩

theorem toPart_toRel {P : Type u} (p : Part P) : toPart (toRel p) = p := by
  apply Part.ext
  ext B
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨A,⟨hA,hx⟩,hu⟩ := p.unique_block x
    have eqA : block (toRel p) x = A := by
      ext y
      constructor
      · rintro ⟨C,hC,hx',hy⟩
        have : C = A := hu C ⟨hC,hx'⟩
        rwa [this] at hy
      · intro hy
        exact ⟨A,hA,hx,hy⟩
    rw [eqA]
    exact hA
  · intro hB
    obtain ⟨x,hx⟩ := p.nonempty_blocks B hB
    refine ⟨x,?_⟩
    ext y
    constructor
    · rintro ⟨C,hC,hx',hy⟩
      obtain ⟨A,_,hu⟩ := p.unique_block x
      have hCB := (hu C ⟨hC,hx'⟩).trans (hu B ⟨hB,hx⟩).symm
      rwa [hCB] at hy
    · intro hy
      exact ⟨B,hB,hx,hy⟩

def F1_partition_equivalence (P : Type u) : Setoid P ≃ Part P where
  toFun := toPart
  invFun := toRel
  left_inv := toRel_toPart
  right_inv := toPart_toRel

/-- A finite form's exact successor is finite. -/
theorem F1_finite_closed {P : Type u} [Finite P] (X : Form P) (k : ℕ) :
    Finite (Sep X) ∧ Finite (Sep (D X k)) := by
  haveI := finite_separations X
  exact ⟨inferInstance,finite_separations (D X k)⟩

/-- A dependent typed family provides the ownership predicates automatically.
    Each form can have a different position type. -/
structure Packed where
  P : Type
  form : Form P

def packedD (X : Packed) (k : ℕ) : Packed := ⟨Sep X.form,D X.form k⟩

def orbit (X : Packed) : List ℕ → Packed
  | [] => X
  | k :: ks => packedD (orbit X ks) k

structure Universe where
  Index : Type
  node : Index → Packed
  next : Index → ℕ → Index
  exact_transition : ∀ i k, node (next i k) = packedD (node i) k
  infinity : ∃ i, Unbounded (node i).form

/-- A genuine simultaneous model of all allowed arities with an arbitrary
    seed and an unbounded-refinement seed. Thus the infinity axiom is not
    postulated as a Lean logical axiom. -/
def seedUniverse (X : Packed) : Universe where
  Index := Bool × List ℕ
  node i := orbit (if i.1 then X else ⟨ℚ,denseForm⟩) i.2
  next i k := (i.1,k :: i.2)
  exact_transition := by intro i k; rfl
  infinity := ⟨(false,[]),dense_unbounded⟩

theorem F1_seed_realization (P : Type) (X : Form P) :
    ∃ M : Universe, ∃ i : M.Index, M.node i = ⟨P,X⟩ :=
  ⟨seedUniverse ⟨P,X⟩,(true,[]),rfl⟩


theorem F1_count_blocks {P : Type u} (r : Setoid P) (U : Finset P) :
    count r U = (U.image (block r)).card := by
  have he : Setoid.ker (block r) = r := Setoid.ext (fun x y => block_eq_iff r x y)
  rw [← he]
  -- Keep the block map of the original relation fixed while rewriting the count.
  have H := count_ker (block r) U
  simpa only [he] using H

theorem orbit_infinite (X : Packed) (h : Infinite (Sep X.form))
    (ks : List ℕ) (hk : ∀ k ∈ ks, 2 ≤ k) :
    Infinite (Sep (orbit X ks).form) := by
  induction ks with
  | nil => exact h
  | cons k ks ih =>
    exact (F4_persistence (orbit X ks).form (hk k (by simp))
      (ih (fun j hj => hk j (by simp [hj])))).2

theorem F4_all_depths (X : Packed) (h : Infinite (Sep X.form))
    (ks : List ℕ) (hk : ∀ k ∈ ks, 2 ≤ k) (hne : ks ≠ []) :
    Infinite (orbit X ks).P ∧ Infinite (Sep (orbit X ks).form) := by
  cases ks with
  | nil => contradiction
  | cons k ks =>
    exact F4_persistence (orbit X ks).form (hk k (by simp))
      (orbit_infinite X h ks (fun j hj => hk j (by simp [hj])))

def stairCol (r : ℕ) (j : Fin (r+1)) : Fin (r+2) → ZMod 2 :=
  fun i => if i.val ≤ j.val then 0 else 1

def stairDiff (r : ℕ) (j : Fin r) : Fin (r+2) → ZMod 2 :=
  stairCol r j.castSucc - stairCol r j.succ

theorem stairDiff_eq (r : ℕ) (j : Fin r) :
    stairDiff r j = (Pi.basisFun (ZMod 2) (Fin (r+2))) j.succ.castSucc := by
  rw [Pi.basisFun_apply]
  funext i
  rw [Pi.single_apply]
  change (if i.val ≤ j.val then (0 : ZMod 2) else 1) -
      (if i.val ≤ j.val+1 then 0 else 1) =
    if i = j.succ.castSucc then 1 else 0
  by_cases h1 : i.val ≤ j.val
  · have h2 : i.val ≤ j.val+1 := by omega
    have h3 : j.succ.castSucc ≠ i := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [if_pos h1,if_pos h2,if_neg (Ne.symm h3),sub_self]
  · by_cases h2 : i.val ≤ j.val+1
    · have h3 : j.succ.castSucc = i := by apply Fin.ext; simp; omega
      simp [h1,h2,h3]
    · have h3 : j.succ.castSucc ≠ i := by intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [if_neg h1,if_neg h2,if_neg (Ne.symm h3),sub_self]

theorem F5_rank (r : ℕ) : Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2) (Set.range (stairDiff r))) = r := by
  have hi : Function.Injective (fun j : Fin r => j.succ.castSucc) := by
    intro a b e
    apply Fin.ext
    have H := congrArg Fin.val e
    simp at H
    omega
  have hl := (Pi.basisFun (ZMod 2) (Fin (r+2))).linearIndependent.comp
    (fun j : Fin r => j.succ.castSucc) hi
  have fe : stairDiff r = (Pi.basisFun (ZMod 2) (Fin (r+2))) ∘
      (fun j : Fin r => j.succ.castSucc) := funext (stairDiff_eq r)
  rw [fe,finrank_span_eq_card hl]
  simp


/-- Canonical binary geometry: the nonzero vectors and nonzero functionals. -/
abbrev V (r : ℕ) := Fin r → ZMod 2
abbrev NZ (r : ℕ) := {v : V r // v ≠ 0}

theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bit_pair (x y : ZMod 2) : x+y=0 ↔ x=y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> decide

theorem vec_self_add (r : ℕ) (x : V r) : x+x=0 := by
  funext i
  exact (bit_pair (x i) (x i)).mpr rfl

theorem vec_add_eq_zero {r : ℕ} (x y : V r) : x+y=0 ↔ x=y := by
  constructor
  · intro h
    funext i
    exact (bit_pair (x i) (y i)).mp (congrFun h i)
  · rintro rfl
    exact vec_self_add r x

theorem avoid_three (r : ℕ) (hr : 2 ≤ r) (a b : V r) :
    ∃ y : V r, y ≠ 0 ∧ y ≠ a ∧ y ≠ b := by
  classical
  by_contra hn
  have hsub : (Finset.univ : Finset (V r)) ⊆ {0,a,b} := by
    intro y _
    by_contra h
    simp at h
    exact hn ⟨y,h.1,h.2.1,h.2.2⟩
  have hc := Finset.card_le_card hsub
  have hcard : ({0,a,b} : Finset (V r)).card ≤ 3 := by
    calc
      _ ≤ ({a,b} : Finset (V r)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({b} : Finset (V r)).card + 1 + 1 := by
        have H := Finset.card_insert_le a ({b} : Finset (V r))
        omega
      _ = 3 := by simp
  have hp : 2^2 ≤ 2^r := Nat.pow_le_pow_right (by decide) hr
  simp [Fintype.card_fun,ZMod.card] at hc
  omega

theorem nonzero_functional_two_values {r : ℕ} (hr : 2 ≤ r)
    (f : V r →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) :
    ∃ a b : NZ r, f a.val = 0 ∧ f b.val = 1 := by
  have h : ∃ b : V r, f b ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hf
    apply LinearMap.ext
    intro x
    exact hn x
  obtain ⟨b,hb⟩ := h
  have hb1 : f b = 1 := (bit_cases (f b)).resolve_left hb
  have hb0 : b ≠ 0 := by intro he; subst b; simp at hb
  obtain ⟨y,hy0,hyb,_⟩ := avoid_three r hr b b
  rcases bit_cases (f y) with h0 | h1
  · exact ⟨⟨y,hy0⟩,⟨b,hb0⟩,h0,hb1⟩
  · have hsum : y+b ≠ 0 := fun he => hyb ((vec_add_eq_zero y b).mp he)
    refine ⟨⟨y+b,hsum⟩,⟨b,hb0⟩,?_,hb1⟩
    rw [map_add,h1,hb1]
    decide

def OmegaForm (r : ℕ) (hr : 2 ≤ r) : Form (NZ r) where
  adm s := ∃ f : V r →ₗ[ZMod 2] ZMod 2, f ≠ 0 ∧
    s = Setoid.ker (fun x : NZ r => f x.val)
  proper s hs := by
    obtain ⟨f,hf,rfl⟩ := hs
    obtain ⟨a,b,ha,hb⟩ := nonzero_functional_two_values hr f hf
    exact ⟨a,b,by change f a.val ≠ f b.val; rw [ha,hb]; decide⟩

theorem omega_binary (r : ℕ) (hr : 2 ≤ r) : BinaryForm (OmegaForm r hr) := by
  intro s
  obtain ⟨f,hf,he⟩ := s.property
  rw [he]
  obtain ⟨a,b,ha,hb⟩ := nonzero_functional_two_values hr f hf
  refine ⟨a,b,?_,?_⟩
  · change f a.val ≠ f b.val
    rw [ha,hb]
    decide
  · intro x
    change f x.val = f a.val ∨ f x.val = f b.val
    rw [ha,hb]
    exact bit_cases _

theorem omega_profile_sum (r : ℕ) (hr : 2 ≤ r) (x y z w : NZ r) :
    profile (OmegaForm r hr) x y = profile (OmegaForm r hr) z w ↔
      x.val+y.val = z.val+w.val := by
  constructor
  · intro h
    funext i
    let f : V r →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
    by_cases hf : f = 0
    · have he := DFunLike.congr_fun hf (x.val+y.val)
      have he' := DFunLike.congr_fun hf (z.val+w.val)
      exact he.trans he'.symm
    · let s : Sep (OmegaForm r hr) :=
        ⟨Setoid.ker (fun x : NZ r => f x.val),⟨f,hf,rfl⟩⟩
      have H := Iff.of_eq (congrFun h s)
      change (f x.val = f y.val ↔ f z.val = f w.val) at H
      change f (x.val+y.val) = f (z.val+w.val)
      rw [map_add,map_add]
      have H' := (bit_pair (f x.val) (f y.val)).trans (H.trans (bit_pair _ _).symm)
      rcases bit_cases (f x.val+f y.val) with h0 | h1 <;>
        rcases bit_cases (f z.val+f w.val) with h0' | h1' <;> simp_all
  · intro h
    funext s
    obtain ⟨f,hf,he⟩ := s.property
    apply propext
    change s.val.r x y ↔ s.val.r z w
    rw [he]
    change f x.val = f y.val ↔ f z.val = f w.val
    have H := congrArg f h
    rw [map_add,map_add] at H
    exact (bit_pair (f x.val) (f y.val)).symm.trans
      ((show f x.val + f y.val = 0 ↔ f z.val + f w.val = 0 by rw [H]).trans
        (bit_pair (f z.val) (f w.val)))

theorem omega_pair_witness (r : ℕ) (hr : 2 ≤ r) (a b : V r) :
    ∃ x y z : NZ r, x.val+y.val = a ∧ y.val+z.val = b := by
  obtain ⟨y,hy0,hya,hyb⟩ := avoid_three r hr a b
  have hxa : a+y ≠ 0 := fun h => hya ((vec_add_eq_zero a y).mp h).symm
  have hzb : y+b ≠ 0 := fun h => hyb ((vec_add_eq_zero y b).mp h)
  refine ⟨⟨a+y,hxa⟩,⟨y,hy0⟩,⟨y+b,hzb⟩,?_,?_⟩
  · change a+y+y = a
    rw [add_assoc,vec_self_add,add_zero]
  · change y+(y+b) = b
    rw [← add_assoc,vec_self_add,zero_add]

theorem F9_omega_complete (r : ℕ) (hr : 2 ≤ r) :
    CompositionComplete (OmegaForm r hr) := by
  rintro A B ⟨x,y,rfl⟩ ⟨z,w,rfl⟩
  obtain ⟨u,v,t,hu,ht⟩ := omega_pair_witness r hr (x.val+y.val) (z.val+w.val)
  refine ⟨profile _ u t, u,v,t,?_,?_,rfl⟩
  · exact (omega_profile_sum r hr _ _ _ _).mpr hu
  · exact (omega_profile_sum r hr _ _ _ _).mpr ht

/-- The profile classes of the canonical geometry are exactly the vectors. -/
def F9_sumEquiv (r : ℕ) (hr : 2 ≤ r) : V r ≃ {A : Code (OmegaForm r hr) // Realized _ A} := by
  have H (a : V r) : ∃ p : NZ r × NZ r, p.1.val+p.2.val = a := by
    obtain ⟨x,y,z,h,_⟩ := omega_pair_witness r hr a 0
    exact ⟨(x,y),h⟩
  let q (a : V r) := Classical.choose (H a)
  have hq (a : V r) : (q a).1.val+(q a).2.val = a := Classical.choose_spec (H a)
  let f (a : V r) : {A : Code (OmegaForm r hr) // Realized _ A} :=
    ⟨profile _ (q a).1 (q a).2,⟨_,_,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have hp := (omega_profile_sum r hr _ _ _ _).mp (congrArg Subtype.val he)
    exact (hq a).symm.trans (hp.trans (hq b))
  · rintro ⟨A,x,y,rfl⟩
    refine ⟨x.val+y.val,Subtype.ext ?_⟩
    exact (omega_profile_sum r hr _ _ _ _).mpr (hq _)


/-- Structural embedding: selected positions and selected separations. -/
structure Emb {P : Type u} {Q : Type v} (X : Form P) (Y : Form Q) where
  pos : P ↪ Q
  sep : Sep X ↪ Sep Y
  preserves : ∀ s x y, E (sep s) (pos x) (pos y) ↔ E s x y

/-- The embedding-preservation component needed in F6. Pair probes of a
    subform also occur in every allowed ambient transformation. -/
def Emb.liftPair {P : Type u} {Q : Type v} {X : Form P} {Y : Form Q}
    (e : Emb X Y) {k : ℕ} (hk : 2 ≤ k) : Emb (D X 2) (D Y k) := by
  have H (s : Sep (D X 2)) :
      ∃ t : Sep (D Y k), ∀ a b : Sep X,
        E t (e.sep a) (e.sep b) ↔ E s a b := by
    obtain ⟨⟨U,hlo,hhi,he⟩,a,b,hd⟩ := s.property
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (show U.card = 2 by omega)
    let R : Setoid (Sep Y) := probeRel Y {e.pos x,e.pos y}
    have hxy' : e.pos x ≠ e.pos y := fun h => hxy (e.pos.injective h)
    have hR (u v : Sep X) : R.r (e.sep u) (e.sep v) ↔ E s u v := by
      change (probeRel Y {e.pos x,e.pos y}).r _ _ ↔ s.val.r _ _
      rw [he,pair_rel Y hxy',pair_rel X hxy,e.preserves,e.preserves]
    have hc : ({e.pos x,e.pos y} : Finset Q).card = 2 := Finset.card_pair hxy'
    let t : Sep (D Y k) := ⟨R,⟨⟨_,by omega,by omega,rfl⟩,
      ⟨e.sep a,e.sep b,fun h => hd ((hR a b).mp h)⟩⟩⟩
    exact ⟨t,hR⟩
  let f (s : Sep (D X 2)) := Classical.choose (H s)
  have hf (s : Sep (D X 2)) := Classical.choose_spec (H s)
  refine ⟨e.sep,⟨f,?_⟩,hf⟩
  intro s t he
  apply (separation_identity (D X 2) s t).mpr
  intro a b
  have h1 := hf s a b
  have h2 := hf t a b
  change f s = f t at he
  change E (f s) (e.sep a) (e.sep b) ↔ E s a b at h1
  change E (f t) (e.sep a) (e.sep b) ↔ E t a b at h2
  rw [← he] at h2
  exact h1.symm.trans h2


theorem F9_profile_card (r : ℕ) (hr : 2 ≤ r) :
    Nat.card {A : Code (OmegaForm r hr) // Realized _ A} = 2^r := by
  rw [← Nat.card_congr (F9_sumEquiv r hr),Nat.card_eq_fintype_card]
  simp [ZMod.card]

theorem F9_canonical_add (r : ℕ) (x y z : NZ r) :
    (x.val+y.val)+(y.val+z.val) = x.val+z.val := by
  rw [add_assoc, ← add_assoc y.val y.val z.val,vec_self_add,zero_add]

/-- Every finite binary form with n positions embeds into the canonical
    geometry of dimension r ≥ n (for nonempty finite position types). -/
def F6_omega_embedding {n r : ℕ} (hn : 0 < n) (hnr : n ≤ r) (hr : 2 ≤ r)
    (X : Form (Fin n)) (hX : BinaryForm X) : Emb X (OmegaForm r hr) := by
  let idx : Fin n → Fin r := Fin.castLE hnr
  have idxinj : Function.Injective idx := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin r => x.val) h)
  let p : Fin n → NZ r := fun i =>
    ⟨Pi.single (idx i) 1,by
      intro h
      have H := congrFun h (idx i)
      simp at H⟩
  have pinj : Function.Injective p := by
    intro i j h
    by_contra hn
    have hi : idx i ≠ idx j := fun hh => hn (idxinj hh)
    have H := congrFun (congrArg Subtype.val h) (idx i)
    change (Pi.single (idx i) 1 : V r) (idx i) =
      (Pi.single (idx j) 1 : V r) (idx i) at H
    simp [Pi.single_apply,hi] at H
  let a : Fin n := ⟨0,hn⟩
  let f (s : Sep X) : V r →ₗ[ZMod 2] ZMod 2 :=
    ∑ i : Fin n, (if E s i a then (0 : ZMod 2) else 1) • LinearMap.proj (idx i)
  have feval (s : Sep X) (i : Fin n) :
      f s (p i).val = if E s i a then 0 else 1 := by
    simp only [f,p,LinearMap.sum_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hE : E s i a <;> simp [hE]
    · intro j _ hji
      have hidx : idx j ≠ idx i := fun h => hji (idxinj h)
      by_cases hE : E s j a <;> simp [hE,hidx,Ne.symm hidx]
    · simp
  have law (s : Sep X) (i j : Fin n) :
      f s (p i).val = f s (p j).val ↔ E s i j := by
    rw [feval,feval]
    have H := binary_parity (hX s) i a j
    change E s i j ↔ (E s i a ↔ E s a j) at H
    have hs : E s a j ↔ E s j a := ⟨s.val.symm,s.val.symm⟩
    rw [hs] at H
    by_cases hi : E s i a <;> by_cases hj : E s j a <;> simp_all
  have fne (s : Sep X) : f s ≠ 0 := by
    intro h
    obtain ⟨i,j,hn⟩ := X.proper s.val s.property
    apply hn
    apply (law s i j).mp
    rw [h]
    rfl
  let q (s : Sep X) : Sep (OmegaForm r hr) :=
    ⟨Setoid.ker (fun x : NZ r => f s x.val),⟨f s,fne s,rfl⟩⟩
  have hl (s : Sep X) (i j : Fin n) :
      E (q s) (p i) (p j) ↔ E s i j := law s i j
  refine ⟨⟨p,pinj⟩,⟨q,?_⟩,hl⟩
  intro s t h
  apply (separation_identity X s t).mpr
  intro i j
  change q s = q t at h
  rw [← hl s,← hl t,h]

end
end FSDT

namespace FSDT
noncomputable section
open Classical
open scoped BigOperators
set_option maxHeartbeats 800000

def unitV {r : ℕ} (i : Fin r) : V r := Pi.single i 1

def pairing {r : ℕ} (a b : V r) : ZMod 2 := ∑ i, a i * b i

theorem pairing_symm {r : ℕ} (a b : V r) : pairing a b = pairing b a := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem pairing_add {r : ℕ} (a b c : V r) :
    pairing (a+b) c = pairing a c + pairing b c := by
  simp [pairing,add_mul,Finset.sum_add_distrib]

theorem pairing_add_right {r : ℕ} (a b c : V r) :
    pairing a (b+c) = pairing a b + pairing a c := by
  rw [pairing_symm a, pairing_add, pairing_symm b, pairing_symm c]

@[simp] theorem pairing_zero {r : ℕ} (a : V r) : pairing 0 a = 0 := by simp [pairing]

@[simp] theorem pairing_unit {r : ℕ} (i : Fin r) (b : V r) : pairing (unitV i) b = b i := by
  unfold pairing
  rw [Finset.sum_eq_single i]
  · simp [unitV]
  · intro j _ hji
    simp [unitV,Pi.single_apply,hji]
  · simp

theorem unitV_ne {r : ℕ} (i : Fin r) : unitV i ≠ 0 := by
  intro h
  have H := congrFun h i
  simp [unitV] at H

theorem unitV_inj {r : ℕ} : Function.Injective (@unitV r) := by
  intro i j h
  by_contra hn
  have H := congrFun h i
  simp [unitV,Pi.single_apply,hn] at H

theorem pairing_eq_zero_imp {r : ℕ} (b : V r) (h : ∀ a, pairing a b = 0) : b = 0 := by
  funext i
  simpa using h (unitV i)

theorem vec_cancel {r : ℕ} (a b c : V r) : a+b = c+b ↔ a=c := add_right_cancel_iff

def Rich {r : ℕ} (A : Set (V r)) : Prop :=
  ∀ w : V r, w ≠ 0 → ∃ a ∈ A, ∃ b ∈ A, pairing a w ≠ pairing b w

def Three {r : ℕ} (A : Set (V r)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c

def PairSum {r : ℕ} (A : Set (V r)) : Set (V r) :=
  {w | w ≠ 0 ∧ ∃ a ∈ A, ∃ b ∈ A, a+b=w}

theorem pairSum_three {r : ℕ} {A : Set (V r)} (h : Three A) : Three (PairSum A) := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := h
  refine ⟨a+b,⟨fun e => hab ((vec_add_eq_zero _ _).mp e),a,ha,b,hb,rfl⟩,
    a+c,⟨fun e => hac ((vec_add_eq_zero _ _).mp e),a,ha,c,hc,rfl⟩,
    b+c,⟨fun e => hbc ((vec_add_eq_zero _ _).mp e),b,hb,c,hc,rfl⟩,?_,?_,?_⟩
  · exact fun e => hbc (add_left_cancel e)
  · intro e
    rw [add_comm a b] at e
    exact hac (add_left_cancel e)
  · exact fun e => hab (add_right_cancel e)

theorem third_of_three {r : ℕ} {A : Set (V r)} (h : Three A) (x y : V r) :
    ∃ c ∈ A, c ≠ x ∧ c ≠ y := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := h
  by_cases hax : a=x
  · by_cases hby : b=y
    · exact ⟨c,hc,by aesop,by aesop⟩
    · exact ⟨b,hb,by aesop,hby⟩
  · by_cases hay : a=y
    · by_cases hbx : b=x
      · exact ⟨c,hc,by aesop,by aesop⟩
      · exact ⟨b,hb,hbx,by aesop⟩
    · exact ⟨a,ha,hax,hay⟩

theorem pairSum_mono_next {r : ℕ} {A : Set (V r)} (h : Three A) :
    PairSum A ⊆ PairSum (PairSum A) := by
  rintro w ⟨hw,a,ha,b,hb,hab⟩
  obtain ⟨c,hc,hca,hcb⟩ := third_of_three h a b
  refine ⟨hw,a+c,⟨fun e => hca ((vec_add_eq_zero _ _).mp e).symm,a,ha,c,hc,rfl⟩,
    c+b,⟨fun e => hcb ((vec_add_eq_zero _ _).mp e),c,hc,b,hb,rfl⟩,?_⟩
  rw [add_assoc a c,← add_assoc c c b,vec_self_add,zero_add,hab]

theorem pairSum_rich {r : ℕ} {A : Set (V r)} (h : Rich A) (h3 : Three A) :
    Rich (PairSum A) := by
  intro w hw
  obtain ⟨a,ha,b,hb,hab⟩ := h w hw
  have hne : a ≠ b := fun e => hab (congrArg (fun x => pairing x w) e)
  obtain ⟨c,hc,hca,hcb⟩ := third_of_three h3 a b
  refine ⟨a+c,⟨fun e => hca ((vec_add_eq_zero _ _).mp e).symm,a,ha,c,hc,rfl⟩,
    b+c,⟨fun e => hcb ((vec_add_eq_zero _ _).mp e).symm,b,hb,c,hc,rfl⟩,?_⟩
  rw [pairing_add,pairing_add]
  exact fun e => hab (add_right_cancel e)

def Grow {r : ℕ} (A : Set (V r)) : ℕ → Set (V r)
  | 0 => A
  | n+1 => PairSum (Grow A n)

theorem grow_three {r : ℕ} {A : Set (V r)} (h : Three A) (n : ℕ) : Three (Grow A n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact pairSum_three ih

theorem grow_rich {r : ℕ} {A : Set (V r)} (h : Rich A) (h3 : Three A) (n : ℕ) :
    Rich (Grow A n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact pairSum_rich ih (grow_three h3 n)

theorem grow_next {r : ℕ} {A : Set (V r)} (h0 : 0 ∈ A) (h3 : Three A)
    (n : ℕ) {w : V r} (hw : w ≠ 0) (h : w ∈ Grow A n) : w ∈ Grow A (n+1) := by
  cases n with
  | zero => exact ⟨hw,w,h,0,h0,add_zero _⟩
  | succ n => exact pairSum_mono_next (grow_three h3 n) h

theorem grow_sums {r : ℕ} {A : Set (V r)} (h0 : 0 ∈ A) (h3 : Three A)
    (n : ℕ) (l : List (V r)) (hl : ∀ x ∈ l, x ∈ A)
    (hlen : l.length ≤ 2^n) (hs : l.sum ≠ 0) : l.sum ∈ Grow A n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp at hs
    | cons a l =>
      have hnil : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons,pow_zero] at hlen; omega)
      subst l
      simpa [Grow] using hl a (by simp)
  | succ n ih =>
    let l₁ := l.take (2^n)
    let l₂ := l.drop (2^n)
    have h₁ : l₁.length ≤ 2^n := by simp [l₁]
    have h₂ : l₂.length ≤ 2^n := by simp [l₂]; rw [pow_succ] at hlen; omega
    have hsplit : l₁.sum + l₂.sum = l.sum := by
      rw [← List.sum_append]; simp [l₁,l₂]
    have ha : ∀ x ∈ l₁, x ∈ A := fun x hx => hl x (List.mem_of_mem_take hx)
    have hb : ∀ x ∈ l₂, x ∈ A := fun x hx => hl x (List.mem_of_mem_drop hx)
    by_cases h1 : l₁.sum = 0
    · have h2 : l₂.sum ≠ 0 := by intro h; rw [h1,h,add_zero] at hsplit; exact hs hsplit.symm
      have h := grow_next h0 h3 n h2 (ih l₂ hb h₂ h2)
      rw [h1,zero_add] at hsplit
      rwa [hsplit] at h
    · by_cases h2 : l₂.sum = 0
      · have h := grow_next h0 h3 n h1 (ih l₁ ha h₁ h1)
        rw [h2,add_zero] at hsplit
        rwa [hsplit] at h
      · exact ⟨hs,l₁.sum,ih l₁ ha h₁ h1,l₂.sum,ih l₂ hb h₂ h2,hsplit⟩


theorem bit_compare (a b c d : ZMod 2) :
    (a = b ↔ c = d) ↔ a+b = c+d := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
  rcases bit_cases c with rfl|rfl <;> rcases bit_cases d with rfl|rfl <;> decide

/-- Selected coordinate geometry in an ambient form. Its row offsets cancel
    when pair probes are compared. -/
structure Grid {P : Type} (X : Form P) {r : ℕ} (A B : Set (V r)) where
  pos : A ↪ P
  sep : B ↪ Sep X
  offset : A → ZMod 2
  law : ∀ (a a' : A) (b : B),
    E (sep b) (pos a) (pos a') ↔ pairing a.val b.val + offset a = pairing a'.val b.val + offset a'

def Grid.step {P : Type} {X : Form P} {r : ℕ} {A B : Set (V r)}
    (g : Grid X A B) (hB : Rich B) {k : ℕ} (hk : 2 ≤ k) :
    Grid (D X k) B (PairSum A) := by
  have H (w : PairSum A) : ∃ s : Sep (D X k), ∀ b b' : B,
      E s (g.sep b) (g.sep b') ↔ pairing b.val w.val = pairing b'.val w.val := by
    obtain ⟨hw,a,ha,a',ha',hsum⟩ := w.property
    let x : A := ⟨a,ha⟩
    let y : A := ⟨a',ha'⟩
    have hxy : g.pos x ≠ g.pos y := by
      intro e
      have he := congrArg Subtype.val (g.pos.injective e)
      change a = a' at he
      exact hw (hsum ▸ (vec_add_eq_zero _ _).mpr he)
    let R := probeRel X {g.pos x,g.pos y}
    have hl (b b' : B) : R.r (g.sep b) (g.sep b') ↔
        pairing b.val w.val = pairing b'.val w.val := by
      change (probeRel X _).r _ _ ↔ _
      rw [pair_rel X hxy,g.law,g.law,bit_compare]
      have he (v : V r) : pairing a v + g.offset x + (pairing a' v + g.offset y)
          = pairing v w.val + (g.offset x + g.offset y) := by
        rw [← hsum,pairing_symm v,pairing_add]
        abel
      change pairing a b.val + g.offset x + (pairing a' b.val + g.offset y) =
        pairing a b'.val + g.offset x + (pairing a' b'.val + g.offset y) ↔ _
      rw [he,he,add_right_cancel_iff]
    obtain ⟨b,hb,b',hb',hne⟩ := hB w.val hw
    let u : B := ⟨b,hb⟩
    let v : B := ⟨b',hb'⟩
    have hc : ({g.pos x,g.pos y} : Finset P).card = 2 := Finset.card_pair hxy
    exact ⟨⟨R,⟨⟨_,by omega,by omega,rfl⟩,g.sep u,g.sep v,
      fun h => hne ((hl u v).mp h)⟩⟩,hl⟩
  let f (w : PairSum A) := Classical.choose (H w)
  have hf (w : PairSum A) := Classical.choose_spec (H w)
  refine ⟨g.sep,⟨f,?_⟩,fun _ => 0,?_⟩
  · intro w w' e
    apply Subtype.ext
    by_contra hne
    have hn : w.val + w'.val ≠ 0 := fun h => hne ((vec_add_eq_zero _ _).mp h)
    obtain ⟨b,hb,b',hb',hd⟩ := hB _ hn
    let u : B := ⟨b,hb⟩
    let v : B := ⟨b',hb'⟩
    have hw := hf w u v
    have hw' := hf w' u v
    change E (f w) _ _ ↔ _ at hw
    change E (f w') _ _ ↔ _ at hw'
    rw [← e] at hw'
    have he := bit_compare _ _ _ _ |>.mp (hw.symm.trans hw')
    apply hd
    change pairing u.val (w.val+w'.val) = pairing v.val (w.val+w'.val)
    rw [pairing_add_right,pairing_add_right]
    rcases bit_cases (pairing u.val w.val) with h1|h1 <;>
    rcases bit_cases (pairing v.val w.val) with h2|h2 <;>
    rcases bit_cases (pairing u.val w'.val) with h3|h3 <;>
    rcases bit_cases (pairing v.val w'.val) with h4|h4 <;>
      rw [h1,h2,h3,h4] at he ⊢ <;> first | exact rfl | exact False.elim (by revert he; decide)
  · intro b b' w
    change E (f w) (g.sep b) (g.sep b') ↔ pairing b.val w.val + 0 = pairing b'.val w.val + 0
    simpa only [add_zero] using hf w b b'


/-- Coordinate frames for the staircase: zero and unit vectors on the
    position side, successive prefix vectors on the separation side. -/
def baseVec (r : ℕ) : Fin (r+1) → V r := Fin.cases 0 unitV

def prefixVec (r : ℕ) (j : Fin (r+1)) : V r := fun i => if i.val < j.val then 1 else 0

theorem baseVec_inj (r : ℕ) : Function.Injective (baseVec r) := by
  intro i j h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact False.elim (unitV_ne j h.symm)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact False.elim (unitV_ne i h)
    | succ j => exact congrArg Fin.succ (unitV_inj h)

theorem prefixVec_zero (r : ℕ) : prefixVec r 0 = 0 := by
  funext i
  simp [prefixVec]

theorem prefixVec_inj (r : ℕ) : Function.Injective (prefixVec r) := by
  intro i j h
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hl
  · let t : Fin r := ⟨i.val,by omega⟩
    have H := congrFun h t
    have hn : ¬ t.val < i.val := by simp [t]
    have hy : t.val < j.val := hl
    simp [prefixVec,hn,hy] at H
  · let t : Fin r := ⟨j.val,by omega⟩
    have H := congrFun h t
    have hn : ¬ t.val < j.val := by simp [t]
    have hy : t.val < i.val := hl
    simp [prefixVec,hn,hy] at H

theorem prefix_adjacent {r : ℕ} (j : Fin r) :
    prefixVec r j.castSucc + prefixVec r j.succ = unitV j := by
  funext i
  change (if i.val < j.val then (1 : ZMod 2) else 0) +
    (if i.val < j.val+1 then 1 else 0) = unitV j i
  by_cases h : i = j
  · subst i
    simp [unitV]
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · have hh : i.val < j.val+1 := by omega
      simp [hlt,hh,unitV,h]
      decide
    · have h1 : ¬ i.val < j.val := by omega
      have h2 : ¬ i.val < j.val+1 := by omega
      simp [h1,h2,unitV,h]

def BaseA (r : ℕ) : Set (V r) := Set.range (baseVec r)
def BaseB (r : ℕ) : Set (V r) := Set.range (prefixVec r)

theorem baseA_zero (r : ℕ) : 0 ∈ BaseA r := ⟨0,rfl⟩
theorem baseB_zero (r : ℕ) : 0 ∈ BaseB r := ⟨0,prefixVec_zero r⟩
theorem baseA_unit {r : ℕ} (i : Fin r) : unitV i ∈ BaseA r := ⟨i.succ,rfl⟩

theorem baseA_three (r : ℕ) (hr : 2 ≤ r) : Three (BaseA r) := by
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  exact ⟨0,baseA_zero r,unitV i,baseA_unit i,unitV j,baseA_unit j,
    Ne.symm (unitV_ne i),Ne.symm (unitV_ne j),
    fun e => (show i ≠ j from by intro h; have H := congrArg Fin.val h; simp [i,j] at H) (unitV_inj e)⟩

theorem baseB_three (r : ℕ) (hr : 2 ≤ r) : Three (BaseB r) := by
  let i : Fin (r+1) := ⟨0,by omega⟩
  let j : Fin (r+1) := ⟨1,by omega⟩
  let k : Fin (r+1) := ⟨2,by omega⟩
  refine ⟨prefixVec r i,⟨i,rfl⟩,prefixVec r j,⟨j,rfl⟩,prefixVec r k,⟨k,rfl⟩,?_,?_,?_⟩
  all_goals intro e; have H := congrArg Fin.val (prefixVec_inj r e); simp [i,j,k] at H

theorem baseA_rich (r : ℕ) : Rich (BaseA r) := by
  intro w hw
  have h : ∃ i, w i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hw (funext hn)
  obtain ⟨i,hi⟩ := h
  exact ⟨unitV i,baseA_unit i,0,baseA_zero r,by simpa using hi⟩

theorem baseB_rich (r : ℕ) : Rich (BaseB r) := by
  intro w hw
  have h : ∃ i, w i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hw (funext hn)
  obtain ⟨i,hi⟩ := h
  refine ⟨prefixVec r i.castSucc,⟨_,rfl⟩,prefixVec r i.succ,⟨_,rfl⟩,?_⟩
  intro e
  have H := congrArg (fun v => pairing v w) (prefix_adjacent i)
  rw [pairing_add,pairing_unit] at H
  exact hi (H.symm.trans ((bit_pair _ _).mpr e))

def coefMap {r : ℕ} (f : Fin r → V r) : V r →ₗ[ZMod 2] V r :=
  ∑ i, (LinearMap.proj i).smulRight (f i)

theorem coefMap_apply {r : ℕ} (f : Fin r → V r) (v : V r) :
    coefMap f v = ∑ i, v i • f i := by
  simp [coefMap,LinearMap.sum_apply]

theorem coefMap_unit {r : ℕ} (f : Fin r → V r) (j : Fin r) :
    coefMap f (unitV j) = f j := by
  rw [coefMap_apply,Finset.sum_eq_single j]
  · simp [unitV]
  · intro i _ h
    simp [unitV,h]
  · simp

theorem sum_unitV {r : ℕ} (w : V r) : (∑ i, w i • unitV i) = w := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [unitV]
  · intro i _ h
    simp [unitV,Ne.symm h]
  · simp

theorem coefMap_baseA_surj (r : ℕ) : Function.Surjective (coefMap (@unitV r)) :=
  fun w => ⟨w,(coefMap_apply _ _).trans (sum_unitV w)⟩

theorem coefMap_baseB_surj (r : ℕ) :
    Function.Surjective (coefMap (fun i : Fin r => prefixVec r i.succ)) := by
  let L := coefMap (fun i : Fin r => prefixVec r i.succ)
  have hprefix (j : Fin (r+1)) : prefixVec r j ∈ L.range := by
    induction j using Fin.cases with
    | zero => rw [prefixVec_zero]; exact L.range.zero_mem
    | succ j => exact ⟨unitV j,coefMap_unit _ _⟩
  have hunit (j : Fin r) : unitV j ∈ L.range := by
    rw [← prefix_adjacent]
    exact L.range.add_mem (hprefix j.castSucc) (hprefix j.succ)
  intro v
  have h : v ∈ L.range := by
    rw [← sum_unitV v]
    exact L.range.sum_mem (fun i _ => L.range.smul_mem (v i) (hunit i))
  exact h

theorem coef_list {r : ℕ} (A : Set (V r)) (h0 : 0 ∈ A)
    (f : Fin r → V r) (hf : ∀ i, f i ∈ A)
    (hs : Function.Surjective (coefMap f)) (w : V r) :
    ∃ l : List (V r), l.length = r ∧ (∀ x ∈ l, x ∈ A) ∧ l.sum = w := by
  obtain ⟨v,hv⟩ := hs w
  let l := (Finset.univ : Finset (Fin r)).toList.map (fun i => v i • f i)
  refine ⟨l,by simp [l],?_,?_⟩
  · intro x hx
    simp only [l,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and] at hx
    obtain ⟨i,rfl⟩ := hx
    rcases bit_cases (v i) with he | he
    · simpa [he] using h0
    · simpa [he] using hf i
  · rw [← hv,coefMap_apply]
    change (((Finset.univ : Finset (Fin r)).val.toList).map (fun i => v i • f i)).sum = _
    rw [Multiset.sum_map_toList]
    rfl

theorem grow_full {r : ℕ} {A : Set (V r)} (h0 : 0 ∈ A) (h3 : Three A)
    (hs : ∀ w : V r, ∃ l : List (V r), l.length = r ∧ (∀ x ∈ l, x ∈ A) ∧ l.sum = w)
    {m : ℕ} (hm : 0 < m) (hrm : r ≤ 2^m) : Grow A m = {v | v ≠ 0} := by
  ext w
  constructor
  · cases m with
    | zero => omega
    | succ m => exact fun h => h.1
  · intro hw
    obtain ⟨l,hlen,hl,h⟩ := hs w
    rw [← h] at hw ⊢
    exact grow_sums h0 h3 m l hl (by omega) hw

theorem grow_baseA_full (r : ℕ) (hr : 2 ≤ r) {m : ℕ} (hm : 0 < m) (hrm : r ≤ 2^m) :
    Grow (BaseA r) m = {v | v ≠ 0} :=
  grow_full (baseA_zero r) (baseA_three r hr)
    (coef_list _ (baseA_zero r) _ baseA_unit (coefMap_baseA_surj r)) hm hrm

theorem grow_baseB_full (r : ℕ) (hr : 2 ≤ r) {m : ℕ} (hm : 0 < m) (hrm : r ≤ 2^m) :
    Grow (BaseB r) m = {v | v ≠ 0} :=
  grow_full (baseB_zero r) (baseB_three r hr)
    (coef_list _ (baseB_zero r) _ (fun i => ⟨i.succ,rfl⟩) (coefMap_baseB_surj r)) hm hrm


/-- A rank-r refinement staircase contains the two coordinate frames. -/
theorem initial_grid {P : Type} (X : Form P) (hX : Unbounded X)
    {k : ℕ} (hk : 2 ≤ k) (r : ℕ) : Nonempty (Grid (D X k) (BaseA r) (BaseB r)) := by
  obtain ⟨p,hp,q,hq,_,h⟩ := F5_staircase X hX hk r
  let ea : Fin (r+1) ≃ BaseA r := Equiv.ofInjective _ (baseVec_inj r)
  let eb : Fin (r+1) ≃ BaseB r := Equiv.ofInjective _ (prefixVec_inj r)
  let pos : BaseA r ↪ Sep X := ea.symm.toEmbedding.trans ⟨p ∘ Fin.castSucc,hp.comp (Fin.castSucc_injective _)⟩
  let sep : BaseB r ↪ Sep (D X k) := eb.symm.toEmbedding.trans ⟨q,hq⟩
  let off (a : BaseA r) : ZMod 2 := if a.val = 0 then 0 else 1
  have ha (i : Fin (r+1)) : (ea i).val = baseVec r i := rfl
  have hb (j : Fin (r+1)) : (eb j).val = prefixVec r j := rfl
  have ho (i j : Fin (r+1)) : pairing (baseVec r i) (prefixVec r j) + off (ea i) =
      (if i.val ≤ j.val then 0 else 1) := by
    rw [show off (ea i) = (if baseVec r i = 0 then 0 else 1) from rfl]
    induction i using Fin.cases with
    | zero => simp [baseVec]
    | succ i =>
      simp only [baseVec,Fin.cases_succ,unitV_ne,if_false,pairing_unit,prefixVec,Fin.val_succ]
      by_cases H : i.val < j.val
      · have H' : i.val+1 ≤ j.val := by omega
        rw [if_pos H,if_pos H']
        decide
      · have H' : ¬ i.val+1 ≤ j.val := by omega
        rw [if_neg H,if_neg H']
        decide
  refine ⟨⟨pos,sep,off,?_⟩⟩
  intro a a' b
  obtain ⟨i,rfl⟩ := ea.surjective a
  obtain ⟨t,rfl⟩ := ea.surjective a'
  obtain ⟨j,rfl⟩ := eb.surjective b
  change E (q (eb.symm (eb j))) (p (Fin.castSucc (ea.symm (ea i))))
    (p (Fin.castSucc (ea.symm (ea t)))) ↔
    pairing (baseVec r i) (prefixVec r j) + off (ea i) =
    pairing (baseVec r t) (prefixVec r j) + off (ea t)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,ho,ho,h]
  change (i.val ≤ j.val ↔ t.val ≤ j.val) ↔
    (if i.val ≤ j.val then (0 : ZMod 2) else 1) = (if t.val ≤ j.val then 0 else 1)
  by_cases hi : i.val ≤ j.val <;> by_cases ht : t.val ≤ j.val <;> simp [hi,ht]

abbrev NonzeroSet (r : ℕ) : Set (V r) := {v | v ≠ 0}

theorem pairSum_nonzero (r : ℕ) (hr : 2 ≤ r) :
    PairSum (NonzeroSet r) = NonzeroSet r := by
  ext w
  constructor
  · exact fun h => h.1
  · intro hw
    obtain ⟨y,hy0,hyw,_⟩ := avoid_three r hr w w
    have hw' : w ≠ 0 := hw
    refine ⟨hw',y,hy0,y+w,fun e => hyw ((vec_add_eq_zero _ _).mp e),?_⟩
    rw [← add_assoc,vec_self_add,zero_add]

theorem nonzero_rich (r : ℕ) (hr : 2 ≤ r) : Rich (NonzeroSet r) := by
  have h := grow_rich (baseA_rich r) (baseA_three r hr) (Nat.clog 2 r)
  rw [grow_baseA_full r hr (Nat.clog_pos (by decide) (by omega)) (Nat.le_pow_clog (by decide) r)] at h
  exact h

/-- From a complete nonzero coordinate grid to the canonical form. Only
    selected separations are used, so ambient higher-arity probes do not
    impair the embedded geometry. The final grid has no row offset. -/
def pairingLM {r : ℕ} (b : V r) : V r →ₗ[ZMod 2] ZMod 2 :=
  ∑ i, b i • LinearMap.proj i

theorem pairingLM_apply {r : ℕ} (b a : V r) : pairingLM b a = pairing a b := by
  simp only [pairingLM,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,pairing]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem pairingLM_surj (r : ℕ) : Function.Surjective (@pairingLM r) := by
  intro f
  refine ⟨fun i => f (unitV i),?_⟩
  apply LinearMap.ext
  intro a
  rw [pairingLM_apply]
  conv_rhs => rw [← sum_unitV a]
  simp [pairing,map_sum,map_smul]

/-- Canonical embedding from a full grid with zero offsets. -/
def Grid.toOmega {P : Type} {X : Form P} {r : ℕ} {hr : 2 ≤ r}
    (g : Grid X (NonzeroSet r) (NonzeroSet r)) (hz : ∀ a, g.offset a = 0) :
    Emb (OmegaForm r hr) X := by
  have H (s : Sep (OmegaForm r hr)) :
      ∃ b : NonzeroSet r, ∀ x y : NZ r,
        E (g.sep b) (g.pos x) (g.pos y) ↔ E s x y := by
    obtain ⟨f,hf,he⟩ := s.property
    obtain ⟨b,hb⟩ := pairingLM_surj r f
    have hn : b ≠ 0 := by
      intro h
      apply hf
      rw [← hb,h]
      apply LinearMap.ext
      intro a
      rw [pairingLM_apply,pairing_symm,pairing_zero]
      rfl
    refine ⟨⟨b,hn⟩,?_⟩
    intro x y
    rw [g.law,hz,hz,add_zero,add_zero,← pairingLM_apply,← pairingLM_apply,hb]
    change _ ↔ s.val.r x y
    rw [he]
    rfl
  let q (s : Sep (OmegaForm r hr)) := g.sep (Classical.choose (H s))
  have hq (s : Sep (OmegaForm r hr)) := Classical.choose_spec (H s)
  refine ⟨g.pos,⟨q,?_⟩,hq⟩
  intro s t e
  apply (separation_identity (OmegaForm r hr) s t).mpr
  intro x y
  have h1 := hq s x y
  have h2 := hq t x y
  change E (q s) _ _ ↔ E s x y at h1
  change E (q t) _ _ ↔ E t x y at h2
  rw [← e] at h2
  exact h1.symm.trans h2


theorem Grid.step_zero {P : Type} {X : Form P} {r : ℕ} {A B : Set (V r)}
    (g : Grid X A B) (hB : Rich B) {k : ℕ} (hk : 2 ≤ k) (b : B) :
    (g.step hB hk).offset b = 0 := rfl

theorem transfer_zero_grid {P : Type} {X : Form P} {r : ℕ}
    {A B C T : Set (V r)} (ha : A = C) (hb : B = T)
    (h : ∃ g : Grid X A B, ∀ a, g.offset a = 0) :
    ∃ g : Grid X C T, ∀ a, g.offset a = 0 := by
  subst C
  subst T
  exact h

theorem full_grid_step {P : Type} {X : Form P} {r : ℕ}
    (g : Grid X (NonzeroSet r) (NonzeroSet r)) (hr : 2 ≤ r)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ g' : Grid (D X k) (NonzeroSet r) (NonzeroSet r), ∀ a, g'.offset a = 0 := by
  have h : ∃ g' : Grid (D X k) (NonzeroSet r) (PairSum (NonzeroSet r)),
      ∀ a, g'.offset a = 0 := ⟨g.step (nonzero_rich r hr) hk,fun a => rfl⟩
  exact transfer_zero_grid rfl (pairSum_nonzero r hr) h

/-- Two consecutive pair-probe lifts apply one pair-sum growth to each
    coordinate frame; other probes may coexist in the ambient form. -/
theorem grid_even (X : Packed) {r : ℕ} (hr : 2 ≤ r)
    (g : Grid X.form (BaseA r) (BaseB r)) (m : ℕ)
    (ks : List ℕ) (hlen : ks.length = 2*m) (hks : ∀ k ∈ ks, 2 ≤ k) :
    ∃ g' : Grid (orbit X ks).form (Grow (BaseA r) m) (Grow (BaseB r) m),
      0 < m → ∀ a, g'.offset a = 0 := by
  induction m generalizing ks with
  | zero =>
    have hnil : ks = [] := List.length_eq_zero_iff.mp (by omega)
    subst ks
    exact ⟨g,fun h => False.elim (by omega)⟩
  | succ m ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks =>
      cases ks with
      | nil => simp at hlen; omega
      | cons l ls =>
        have hlen' : ls.length = 2*m := by simp only [List.length_cons] at hlen; omega
        obtain ⟨g',_⟩ := ih ls hlen' (fun j hj => hks j (by simp [hj]))
        let g₁ := g'.step (grow_rich (baseB_rich r) (baseB_three r hr) m)
          (hks l (by simp))
        let g₂ := g₁.step (grow_rich (baseA_rich r) (baseA_three r hr) (m+1))
          (hks k (by simp))
        exact ⟨g₂,fun _ _ => rfl⟩

theorem grid_full_after (X : Packed) {r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    (hrm : r ≤ 2^m) (g : Grid X.form (BaseA r) (BaseB r))
    (ks : List ℕ) (hlen : 2*m ≤ ks.length) (hks : ∀ k ∈ ks, 2 ≤ k) :
    ∃ g' : Grid (orbit X ks).form (NonzeroSet r) (NonzeroSet r),
      ∀ a, g'.offset a = 0 := by
  induction ks with
  | nil => simp at hlen; omega
  | cons k ks ih =>
    by_cases h : 2*m ≤ ks.length
    · obtain ⟨g',_⟩ := ih h (fun j hj => hks j (by simp [hj]))
      exact full_grid_step g' hr (hks k (by simp))
    · have h' : (k::ks).length = 2*m := by simp only [List.length_cons] at *; omega
      have H : ∃ g' : Grid (orbit X (k::ks)).form
          (Grow (BaseA r) m) (Grow (BaseB r) m), ∀ a, g'.offset a = 0 := by
        obtain ⟨g',hzero⟩ := grid_even X hr g m (k::ks) h' hks
        exact ⟨g',hzero hm⟩
      exact transfer_zero_grid (grow_baseA_full r hr hm hrm) (grow_baseB_full r hr hm hrm) H

theorem orbit_append (X : Packed) (ks ls : List ℕ) :
    orbit X (ks ++ ls) = orbit (orbit X ls) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.cons_append,orbit,ih]

/-- F6 core: every allowed transformation path from an unbounded root
    contains the full canonical geometry by depth 1 + 2 m, provided
    0 < m and r ≤ 2^m. The embedding persists at every greater depth. -/
theorem F6_canonical_at_depth (X : Packed) (hX : Unbounded X.form)
    (r m : ℕ) (hr : 2 ≤ r) (hm : 0 < m) (hrm : r ≤ 2^m)
    (ks : List ℕ) (hks : ∀ k ∈ ks, 2 ≤ k) (hlen : 1+2*m ≤ ks.length) :
    Nonempty (Emb (OmegaForm r hr) (orbit X ks).form) := by
  induction ks using List.reverseRecOn with
  | nil => simp at hlen
  | append_singleton ls k ih =>
    obtain ⟨g⟩ := initial_grid X.form hX (hks k (by simp)) r
    have hlen' : 2*m ≤ ls.length := by simp at hlen; omega
    obtain ⟨g',hz⟩ := grid_full_after (packedD X k) hr hm hrm g ls hlen'
      (fun j hj => hks j (by simp [hj]))
    rw [orbit_append]
    exact ⟨g'.toOmega hz⟩

/-- The exact logarithmic depth bound of F6. -/
theorem F6_canonical_universality (X : Packed) (hX : Unbounded X.form)
    (r : ℕ) (hr : 2 ≤ r) (ks : List ℕ) (hks : ∀ k ∈ ks, 2 ≤ k)
    (hlen : 1+2*Nat.clog 2 r ≤ ks.length) :
    Nonempty (Emb (OmegaForm r hr) (orbit X ks).form) :=
  F6_canonical_at_depth X hX r (Nat.clog 2 r) hr
    (Nat.clog_pos (by decide) (by omega)) (Nat.le_pow_clog (by decide) r) ks hks hlen

def Emb.comp {P Q R : Type} {X : Form P} {Y : Form Q} {Z : Form R}
    (e : Emb X Y) (f : Emb Y Z) : Emb X Z where
  pos := e.pos.trans f.pos
  sep := e.sep.trans f.sep
  preserves s x y := (f.preserves (e.sep s) (e.pos x) (e.pos y)).trans (e.preserves s x y)

/-- Arbitrary finite position types, including the empty form. -/
def F6_omega_embedding_finite {P : Type} [Fintype P] {r : ℕ}
    (hnr : Fintype.card P ≤ r) (hr : 2 ≤ r)
    (X : Form P) (hX : BinaryForm X) : Emb X (OmegaForm r hr) := by
  by_cases hp : Nonempty P
  · let idx : P → Fin r := Fin.castLE hnr ∘ Fintype.equivFin P
    have idxinj : Function.Injective idx := by
      intro i j h
      apply (Fintype.equivFin P).injective
      exact Fin.ext (congrArg (fun x : Fin r => x.val) h)
    let p : P → NZ r := fun i =>
      ⟨unitV (idx i),unitV_ne _⟩
    have pinj : Function.Injective p := fun i j h =>
      idxinj (unitV_inj (congrArg Subtype.val h))
    let a : P := Classical.choice hp
    let f (s : Sep X) : V r →ₗ[ZMod 2] ZMod 2 :=
      ∑ i : P, (if E s i a then (0 : ZMod 2) else 1) • LinearMap.proj (idx i)
    have feval (s : Sep X) (i : P) :
        f s (p i).val = if E s i a then 0 else 1 := by
      simp only [f,p,unitV,LinearMap.sum_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hE : E s i a <;> simp [hE]
      · intro j _ hji
        have hidx : idx j ≠ idx i := fun h => hji (idxinj h)
        by_cases hE : E s j a <;> simp [hE,hidx,Ne.symm hidx]
      · simp
    have law (s : Sep X) (i j : P) :
        f s (p i).val = f s (p j).val ↔ E s i j := by
      rw [feval,feval]
      have H := binary_parity (hX s) i a j
      change E s i j ↔ (E s i a ↔ E s a j) at H
      have hs : E s a j ↔ E s j a := ⟨s.val.symm,s.val.symm⟩
      rw [hs] at H
      by_cases hi : E s i a <;> by_cases hj : E s j a <;> simp_all
    have fne (s : Sep X) : f s ≠ 0 := by
      intro h
      obtain ⟨i,j,hn⟩ := X.proper s.val s.property
      apply hn
      apply (law s i j).mp
      rw [h]
      rfl
    let q (s : Sep X) : Sep (OmegaForm r hr) :=
      ⟨Setoid.ker (fun x : NZ r => f s x.val),⟨f s,fne s,rfl⟩⟩
    have hl (s : Sep X) (i j : P) :
        E (q s) (p i) (p j) ↔ E s i j := law s i j
    refine ⟨⟨p,pinj⟩,⟨q,?_⟩,hl⟩
    intro s t h
    apply (separation_identity X s t).mpr
    intro i j
    change q s = q t at h
    rw [← hl s,← hl t,h]
  · have absurdSep (s : Sep X) : False := by
      obtain ⟨x,y,_⟩ := X.proper s.val s.property
      exact hp ⟨x⟩
    refine ⟨⟨fun p => False.elim (hp ⟨p⟩),?_⟩,
      ⟨fun s => (absurdSep s).elim,?_⟩,?_⟩
    · intro x; exact (hp ⟨x⟩).elim
    · intro s; exact (absurdSep s).elim
    · intro s; exact (absurdSep s).elim

/-- F6 in its complete finite universality form: any finite binary form
    with n positions embeds every descendant at depth ≥ 1+2 ceil(log₂(max(n,3))). -/
theorem F6_finite_universality (X : Packed) (hX : Unbounded X.form)
    {P : Type} [Fintype P] (Y : Form P) (hY : BinaryForm Y)
    (ks : List ℕ) (hks : ∀ k ∈ ks, 2 ≤ k)
    (hlen : 1+2*Nat.clog 2 (max (Fintype.card P) 3) ≤ ks.length) :
    Nonempty (Emb Y (orbit X ks).form) := by
  let r := max (Fintype.card P) 3
  have hr : 2 ≤ r := by dsimp [r]; omega
  obtain ⟨g⟩ := F6_canonical_universality X hX r hr ks hks hlen
  exact ⟨(F6_omega_embedding_finite (le_max_left _ _) hr Y hY).comp g⟩

/-- Interpret an arbitrary allowed path in a universe. The list is stored
    in reverse chronological order, just as in orbit. -/
def Universe.walk (M : Universe) (i : M.Index) : List ℕ → M.Index
  | [] => i
  | k :: ks => M.next (M.walk i ks) k

theorem Universe.walk_exact (M : Universe) (i : M.Index) (ks : List ℕ) :
    M.node (M.walk i ks) = orbit (M.node i) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [Universe.walk,orbit,M.exact_transition,ih]

/-- F6 in every model of the eight axiom groups. One unbounded seed chosen
    by VIII works simultaneously for every finite binary target. -/
theorem F6_universe (M : Universe) :
    ∃ i : M.Index, ∀ (P : Type) [Fintype P] (Y : Form P), BinaryForm Y →
    ∀ ks : List ℕ, (∀ k ∈ ks, 2 ≤ k) →
    1+2*Nat.clog 2 (max (Fintype.card P) 3) ≤ ks.length →
    Nonempty (Emb Y (M.node (M.walk i ks)).form) := by
  obtain ⟨i,hi⟩ := M.infinity
  refine ⟨i,?_⟩
  intro P inst Y hY ks hks hlen
  rw [M.walk_exact]
  exact F6_finite_universality (M.node i) hi Y hY ks hks hlen

/-- F9: arbitrary-dimensional canonical binary geometries appear in every
    FSDT universe, along every allowed path after the logarithmic depth
    bound. The realized profiles of each selected canonical subform have
    total composition and cardinal 2^r, with addition as in F9_canonical_add. -/
theorem F9_universal_emergence (M : Universe) :
    ∃ i : M.Index, ∀ (r : ℕ) (hr : 2 ≤ r) (ks : List ℕ),
      (∀ k ∈ ks, 2 ≤ k) → 1+2*Nat.clog 2 r ≤ ks.length →
      Nonempty (Emb (OmegaForm r hr) (M.node (M.walk i ks)).form) ∧
      CompositionComplete (OmegaForm r hr) ∧
      Nat.card {A : Code (OmegaForm r hr) // Realized _ A} = 2^r := by
  obtain ⟨i,hi⟩ := M.infinity
  refine ⟨i,?_⟩
  intro r hr ks hks hlen
  rw [M.walk_exact]
  exact ⟨F6_canonical_universality (M.node i) hi r hr ks hks hlen,
    F9_omega_complete r hr,F9_profile_card r hr⟩

end
end FSDT

/- Kernel axiom audit for the principal results. -/
#print axioms FSDT.F1_partition_equivalence
#print axioms FSDT.F1_count_blocks
#print axioms FSDT.F1_seed_realization
#print axioms FSDT.F2_infinity
#print axioms FSDT.F3_identity
#print axioms FSDT.F4_all_depths
#print axioms FSDT.F5_staircase
#print axioms FSDT.F5_rank
#print axioms FSDT.Emb.liftPair
#print axioms FSDT.F6_omega_embedding
#print axioms FSDT.F7_deterministic
#print axioms FSDT.F7_associative
#print axioms FSDT.F8_space
#print axioms FSDT.F8_character_nonzero
#print axioms FSDT.F8_character_injective
#print axioms FSDT.F9_omega_complete
#print axioms FSDT.F9_sumEquiv
#print axioms FSDT.F9_profile_card
#print axioms FSDT.F10_dense_refinement
#print axioms FSDT.F11_shadow
#print axioms FSDT.F11_diagonal
#print axioms FSDT.F12_deterministic
#print axioms FSDT.F13_branching
#print axioms FSDT.grow_sums
#print axioms FSDT.Grid.step
#print axioms FSDT.grow_baseA_full
#print axioms FSDT.grow_baseB_full
#print axioms FSDT.grid_full_after
#print axioms FSDT.F6_canonical_universality
#print axioms FSDT.F6_finite_universality
#print axioms FSDT.F6_universe
#print axioms FSDT.F9_universal_emergence
