import Critical.AlarmMaskEvidence
import FixedMass.RareSelectedWeightedApproximation
import FixedMass.RareWeightedExclusions

/-! The selected nonlinear error is tested on a single countable
family. Weak rather than strong compactness of the observed operators
suffices to pass these inequalities to the continuum profiles. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

def units (d : RareWeightedProbeFamily) (R Q i k : ℕ) :=
  rareWeightedProbeNorm (d.test R i)*rareWeightedProbeNorm (d.test Q k)

def Weighted (d : RareWeightedProbeFamily)
    (X : ℕ → ℕ → RealOp) (G : RareWeightedTestIndex → ℕ → ℝ)
    (r : ℕ → ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ R Q i k, ∃ e : ℕ → ℝ,
    Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ‖⟪X j n (d.asLp R i),d.asLp Q k⟫_ℝ - G (j,R,Q,i,k) n‖ ≤
        C*(r j n)^2*(1+|Real.log (r j n)|)^p*units d R Q i k+e n

theorem Weighted.sub {d : RareWeightedProbeFamily}
    {X : ℕ → ℕ → RealOp} {G : RareWeightedTestIndex → ℕ → ℝ}
    {r : ℕ → ℕ → ℝ} (a : Weighted d X G r) {ρ : ℕ → ℕ} (ht : StrictMono ρ) :
    Weighted d (fun j => X j ∘ ρ) (fun u => G u ∘ ρ) (fun j => r j ∘ ρ) := by
  obtain ⟨C,p,hC,h⟩ := a
  refine ⟨C,p,hC,h.mono fun j hj R Q i k => ?_⟩
  obtain ⟨e,he,hb⟩ := hj R Q i k
  exact ⟨e ∘ ρ,he.comp ht.tendsto_atTop,ht.tendsto_atTop.eventually hb⟩

theorem Weighted.weak {d : RareWeightedProbeFamily}
    {X : ℕ → ℕ → RealOp} {G : RareWeightedTestIndex → ℕ → ℝ}
    {r : ℕ → ℕ → ℝ} (a : Weighted d X G r) {T : ℕ → RealOp}
    (ht : ∀ j f g, Tendsto (fun n => ⟪X j n f,g⟫_ℝ) atTop (𝓝 ⟪T j f,g⟫_ℝ)) :
    Weighted d (fun j _ => T j) G r := by
  obtain ⟨C,p,hC,h⟩ := a
  refine ⟨C,p,hC,h.mono fun j hj R Q i k => ?_⟩
  obtain ⟨e,he,hb⟩ := hj R Q i k
  have hw := he.add ((ht j (d.asLp R i) (d.asLp Q k)).dist
    (tendsto_const_nhds (x := ⟪T j (d.asLp R i),d.asLp Q k⟫_ℝ)))
  rw [dist_self,add_zero] at hw
  refine ⟨_,hw,?_⟩
  filter_upwards [hb] with n hn
  rw [← add_assoc,← dist_eq_norm,dist_comm _ (⟪T j (d.asLp R i),d.asLp Q k⟫_ℝ)]
  rw [← dist_eq_norm] at hn
  rw [add_comm _ (dist _ _)]
  exact (dist_triangle _ _ _).trans (add_le_add le_rfl hn)

def Matches (d : RareWeightedProbeFamily)
    (G : RareWeightedTestIndex → ℕ → ℝ) {t : ℕ → ℝ} (ht : ∀ j, 0 < t j)
    (h : EuclideanRealL2) : Prop :=
  ∀ j R Q i k, Tendsto (G (j,R,Q,i,k)) atTop
    (𝓝 ⟪rareLinearDiagonal (ht j) (t j) (d.asLp R i) (d.asLp Q k),h⟫_ℝ)

theorem weighted_weak_error {d : RareWeightedProbeFamily}
    {G : RareWeightedTestIndex → ℕ → ℝ} {r : ℕ → ℕ → ℝ}
    {T : ℕ → RealOp} (a : Weighted d (fun j _ => T j) G r)
    {t η : ℕ → ℝ} {u b : ℝ} (ht : ∀ j, 0 < t j) (hg : Matches d G ht h)
    (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1) (hu : 0 < u) (hb : 0 < b)
    (hlo : ∀ j, u*b^j ≤ η j)
    (hr : ∀ j, Tendsto (r j) atTop (𝓝 (η j))) :
    ∀ k : RareWeakPDETest, ∃ (D : ℝ) (p : ℕ), 0 ≤ D ∧
      ∀ (j : ℕ) (g : Coordinates 4 → ℝ) (hm : Continuous g) (hc : HasCompactSupport g)
        (N : ℝ), 0 ≤ N → (∀ y, rareProfileWeight y*‖g y‖ ≤ N) →
      let f := rareContinuousCompactLp g hm hc
      ‖⟪T j k.asLp,f⟫_ℝ - (∫ y, h y * rareScaledHeatFn (t j) k.value y *
        rareEuclideanHeatAtTime (t j) f y)‖ ≤ D*((j:ℝ)+1)^p*(η j)^2*N := by
  obtain ⟨C,p,hC,hh⟩ := a
  obtain ⟨E,hE,hse⟩ := d.exists_weighted_approximation_on_selected_samples
    η t hη hη₁ ht hu hb hC hlo p T (fun j _ => T j) h r hr
    (fun j R Q i k => G (j,R,Q,i,k)) hg (fun _ _ _ => tendsto_const_nhds) hh
  intro k
  obtain ⟨A,hA,hk⟩ := hse k
  refine ⟨E*A,p,mul_nonneg hE hA,?_⟩
  intro j g hm hc N hN hn f
  have hb (y : Coordinates 4) : (1+‖y‖)^12*‖g y‖ ≤ N := by
    refine le_trans ?_ (hn y)
    unfold rareProfileWeight
    have hy : ‖y‖ ≤ Real.sqrt (squareSum y) :=
      Real.le_sqrt_of_sq_le (rare_norm_sq_le_squareSum y)
    gcongr
  have he : (∫ y, h y * rareScaledHeatFn (t j) k.value y * rareEuclideanHeatAtTime (t j) f y) =
      ∫ y, h y * (rareEuclideanHeatAtTime (t j) k.asLp y * rareEuclideanHeatAtTime (t j) f y) := by
    have hu : ⇑(rareEuclideanHeatAtTime (t j) k.asLp) =ᵐ[volume]
        rareScaledHeatFn (t j) k.value :=
      rareEuclideanHeatAtTime_coe_of_toLp _ k.value
        (k.smooth.continuous.memLp_of_hasCompactSupport k.compact)
    refine integral_congr_ae ?_
    filter_upwards [hu] with y hy
    rw [hy,mul_assoc]
  rw [he]
  exact (hk j f g N hm hc (rareContinuousCompactLp_coe g hm hc) hN hb).trans_eq (by ring)

end Critical.Shield.Alarm

