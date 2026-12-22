import Critical.AnnulusFrozenShield
import Critical.AnnulusFrozenSample

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


/-- Local observations on a given prefix, with no global sample law
or regularity imposed on unvisited faces. -/
structure LockedTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m) (k : ℕ) (κ H : ℝ) : Prop where
  trusted : ∀ j < k, a.trusted (supply P) j
  forbid : ∀ j (hj : j < k) (hb : j < a.r.k) (u : Fin (a.r.tiles j).n),
    let v : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
      ⟨a,trivial,j,hb,u,fun l hl => (trusted l (hl.trans hj)).safe⟩
    ∀ A, ¬ ShieldTrial W φ v A κ κ H

variable {a : Course (Space Ω) m} {k d : ℕ} {κ₀ γ Q : ℝ}

theorem LockedTests.price (h : LockedTests W φ a k κ₀ H)
    (hκ : 0 < κ₀) (hd : d ≤ k) (hb : k ≤ a.r.k) (hQ : Q ≤ H) :
    Cloud.LocalPrice W φ a d (κ₀/2) Q := by
  intro j hj u l hl y R hr he X hx
  have hj' := hj.trans_le hd
  let v : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨a,trivial,j,hj'.trans_le hb,u,fun i hi => (h.trusted i (hi.trans hj')).safe⟩
  have hs : Shrink W φ v X (κ₀/2) := ⟨l,hl,y,R,hr,he,hx⟩
  have h₀ : 0 ≤ Real.exp (-(κ₀/2)*a.i.length)*(supply P).real X :=
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  rw [Set.inter_comm]
  rcases le_or_gt ((supply P).real X) (Real.exp (-Q*a.i.length)) with hX|hX
  · exact (measureReal_mono Set.inter_subset_left).trans (hX.trans (le_add_of_nonneg_left h₀))
  refine le_trans (le_of_not_ge ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
  intro hf
  exact h.forbid j hj' (hj'.trans_le hb) u X
    ⟨fun i hi => h.trusted i (hi.trans hj'),hs.shield hκ,
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hQ)
        a.i.length_pos.le)).trans hX.le,
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (half_le_self hκ.le)) a.i.length_pos.le)) measureReal_nonneg).trans hf⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem locked_crop {i : Cutoff} {c x : ℝ} {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Mesh q.setup N (micro L B i)) (j : ℕ) (hj : j < k) (hj' : j < r.k)
    (hκ : 0 < κ₀) (hQ : Q ≤ H)
    (h : LockedTests W φ (Locked.physical W φ m L B N i c x hG hn r) k κ₀ H)
    (hv : Regular (Locked.physical W φ m L B N i c x hG hn r))
    (hp : m.padding φ i r 0 ≤ κ₀*Real.sqrt (r.t (j+1))) :
    Crop W (r.pos (j+1)) (fun z => m.masksAt W φ i r (matrixKinetic G hG)
      (matrixHeat G hG) hn c (restore W z) j) κ₀ i.length Q := by
  intro u y X ha
  let p := Locked.physical W φ m L B N i c x hG hn r
  let v : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨p,trivial,j,hj',u,fun l hl => (h.trusted l (hl.trans hj)).safe⟩
  let D := rawInfo W (Metric.closedBall y (κ₀ * Real.sqrt (r.t (j+1))))
  let b := matrixHeat G hG
  let S := m.active W φ i r B c (matrixKinetic G hG) b hn j u
  have he : ∃ U : Set (Tape v.j), MeasurableSet U ∧ S = m.data W φ v.p.i v.p.r v.j ⁻¹' U :=
    ⟨_,m.event_measurable i r B c (matrixKinetic G hG) b hn j u,
      m.active_eq W φ i r B c (matrixKinetic G hG) b hn j u⟩
  have hs : S ⊆ v.site.relaxed := by
    refine Set.Subset.trans ?_ v.site.included
    intro z hz
    have hh := m.alarms W r b hn (original W φ i B c (matrixKinetic G hG)) j u hz
    change m.alarm r b (⌊i.length⌋₊:ℝ) j
      (m.prior W r b hn (original W φ i B c (matrixKinetic G hG)) j)
      ((r.tiles j).center u) z at hh
    unfold b at hh
    rw [m.locked_prior W φ i r hn hG hv hj'.le] at hh
    exact hh
  have h₀ : Separate W φ v κ₀ D := raw_separate W φ v y hκ hp le_rfl
  have he' : MeasurableSet (restore W ⁻¹' S) := by
    obtain ⟨U,hu,hU⟩ := he
    rw [hU]
    exact (hu.preimage (m.data_measurable _ _ _ _ _)).preimage (restore_measurable _)
  have hc' := h₀.threshold (fun l hl => h.trusted l (hl.trans hj)) (h.forbid j hj hj' u) he hs
  have hh' := Cloud.conditional D.le ha he' (Real.exp_pos _).le hc'
  exact hh'.trans (add_le_add le_rfl (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hQ) i.length_pos.le)))

end Critical.Shield.Method
