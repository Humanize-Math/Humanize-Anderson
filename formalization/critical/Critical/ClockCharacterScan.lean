import Critical.ClockCharacterRaw

/-! Stationary screened fields satisfy the weighted insertion bounds simultaneously on all arcs. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}

theorem even_covariance (h : b.p.Origin W φ L B) (hj : j ≤ r.k)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (k : Grid 4) :
    TwoLoop.Physical.Character.covariance μ₀ (r.field j t) 0 (-k) =
      TwoLoop.Physical.Character.covariance μ₀ (r.field j t) 0 k := by
  apply integral_congr_ae
  filter_upwards with z
  let e := Classical.choice (r.exists_field h.regular hj ht z)
  have hi (u) : unitTorusL2Conjugation (e.R u) = e.R (unitTorusL2Conjugation u) := by
    let l : UnitTorusDomain := ⟨e.R u,e.eqn.inDomain _⟩
    have hc := e.eqn.inverse_apply (unitTorusDomainConjugation l)
    rw [h.reflects j z (sq_pos_of_pos (Real.exp_pos t)),show Local.op b.p.a ((b.p.pre j).A z) ((Real.exp t)^2) l = u from
      e.eqn.apply_inverse _] at hc
    exact hc.symm
  have hk (f) : unitTorusL2Conjugation ((b.p.pre j).V z f) =
      (b.p.pre j).V z (unitTorusL2Conjugation f) := h.real _ _ _
  have hf (f) : unitTorusL2Conjugation (r.field j t z f) =
      r.field j t z (unitTorusL2Conjugation f) := by
    have he := r.field_eq j t z
    rw [min_eq_left hj] at he
    rw [he e]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.mul_apply,map_neg,map_add,hk,hi]
  let f := r.field j t z unitVector -
    (TwoLoop.Physical.Projection.mode μ₀ (r.field j t) 0 : ℂ) • unitVector
  have hu : unitTorusL2Conjugation unitVector = unitVector := by
    change unitTorusL2Conjugation (torusOperatorMode 1 0) = torusOperatorMode 1 0
    rw [unitTorusL2Conjugation_mode,neg_zero]
  have hi : unitTorusL2Conjugation f = f := by
    unfold f
    simp only [map_sub,unitTorusL2Conjugation_smul,hf,hu,Complex.conj_ofReal]
  change ‖Mass.coeff f (-k)‖^2 = ‖Mass.coeff f k‖^2
  have he := inner_unitTorusL2Conjugation (torusOperatorMode 1 k) f
  rw [unitTorusL2Conjugation_mode,hi] at he
  rw [Mass.coeff,he,Complex.norm_conj]
  rfl

theorem PeelControl.uniform_tensors (h : PeelControl W φ q m L B J rates e) (d : Family m)
    {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 3) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, let x := r.logRadius (j+1)
        Bounds (Force.tensor (I := Fin n) μ₀ (r.field j x) x) x (tiny N^(512*(n-2))) ∧
        Bounds (fun z => Force.tensor (I := Fin n) μ₀ (r.field j x) x z -
          Force.tensor μ₀ (r.field (j+1) x) x z) x (chargeFee N) := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by omega : 0 < n) (by omega)
  have hw := TwoLoop.Physical.Character.weighted_eventually (μ := μ₀) hC hκ hn hu
  filter_upwards [h.slot_windows (scope := scope),hp,hw] with N hs hp hw
  intro b hb hh r j hj x
  subst N
  have ho := hh.1.origin
  have pr := hp r ho rfl (hs b rfl hh r)
  have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
  have h₂ := pr.kernel _ hj _ (r.outgoing hj)
  obtain ⟨ha,hb⟩ := hw h₁ h₂ (pr.slots _ hj.le _ (r.incoming hj)).1
    (pr.slots _ hj _ (r.outgoing hj)).1 (pr.changes j hj)
  obtain ⟨a,K,J,ha',hK,hJ,hy,hc,he⟩ := hb.rate
  refine ⟨ha,⟨a,K,J,ha',hK,hJ,?_,hc,he⟩⟩
  intro z i l
  rw [norm_sub_rev]
  exact hy z i l

theorem PeelControl.spectral_charges (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, ∀ {G : KineticMatrix}, matrixCube G (1/8) →
        let x := r.logRadius (j+1)
        Charges μ₀ (r.field j x) (r.field (j+1) x) G x N := by
  filter_upwards [h.uniform_tensors (scope := scope) d le_rfl (by decide : 2 ≤ 3),
    h.uniform_tensors (scope := scope) d (by decide : 2 ≤ 3) le_rfl,
    eventually_gt_atTop (0:ℝ)] with N hp ht hN
  intro b hb hh r j hj G hG x
  have ho := hh.1.origin
  have hu := (OffBall.Source.interval m r hj.le (r.incoming hj)).2.trans
    (b.p.r.unit _ ((hj.le.trans r.prior).trans_lt b.inside))
  obtain ⟨ha,hA⟩ := hp b hb hh r j hj
  obtain ⟨hc,hC⟩ := ht b hb hh r j hj
  rw [show 512*(2-2) = 0 by decide,pow_zero] at ha
  rw [show 512*(3-2) = 512 by decide,tiny_512 hN,← one_div] at hc
  exact collect hG hu (r.inputs ho hj.le (r.incoming hj)) (r.inputs ho hj (r.outgoing hj))
    (r.stationary ho d.moving hj.le (r.incoming hj)) (r.stationary ho d.moving hj (r.outgoing hj))
    (even_covariance ho hj.le (r.incoming hj)) (even_covariance ho hj (r.outgoing hj)) ha hA hc hC

end Critical.Shield.Method
