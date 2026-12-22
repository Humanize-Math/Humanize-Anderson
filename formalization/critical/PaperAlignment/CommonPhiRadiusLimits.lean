import PaperAlignment.CommonPhiRadiusModes
import PaperAlignment.CommonPhiMicroLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiRadiusLimitsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
open Alarm Method
open scoped ScoreNoise ContinuousMap ENNReal
open Tangent.Cylindrical
set_option synthInstance.maxHeartbeats 150000
local instance commonPhiRadiusLimitsRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiRadiusLimitsRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Delayed
variable {A x₀ Cₘ J α : ℝ} {M : ℕ} {ha : 0 < α} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}
open PhiPlane (delayTolerance factor)

/-- For each fixed entry of the test list there are arbitrarily early
layers where both means have the required upper bounds and both centered
errors are small in order n. The applied vector is the raw lift of the
fixed test. There is no auxiliary smoothing parameter. -/
def CostlyLiftLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ)
    (l : Direct.List) (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ r : ℕ, ∀ η : ℝ, 0 < η → ∃ᶠ u in atTop,
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).CostlyLift (terminalFace a)
            (expense m' (sourceExponent m')) J (l.probe r) u n η

omit [StandardBorelSpace Ω] in
theorem CostlyLiftLimit.observations (hJ : 1 ≤ J) (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (h : CostlyLiftLimit W φ m A x₀ Cₘ J l hB d₀) :
    CostlyObservations W φ m A x₀ Cₘ J ha l hB d₀ := by
  intro r d
  have hf := PhiPlane.factor_nonneg hJ hδ
  let D := expense m (sourceExponent m)
  have hp := half_pos (PhiPlane.delayTolerance_pos D hf d)
  obtain ⟨M,hM⟩ := PhiPlane.test_period (l.probe r)
  have he := (PhiPlane.removeError_zero q α (l.probe r)).eventually (ge_mem_nhds hp)
  obtain ⟨u,ht,hu,hε⟩ := ((h r _ hp).and_eventually
    ((eventually_ge_atTop d).and he)).exists
  refine ⟨{u},Finset.singleton_nonempty _,?_,?_⟩
  · intro j hj
    exact (Finset.mem_singleton.mp hj).symm ▸ hu
  filter_upwards [ht] with b hb
  filter_upwards [hb] with B hB'
  filter_upwards [hB',eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((M:ℝ)/β))] with n hn hn' hN
  intro a i c Gₐ M' hsite p
  refine PhiPlane.costly_lift_delay _ hn' rfl hu ?_ hM hN ?_ ?_
  · exact hf
  · exact hε
  · exact hn a i c Gₐ M' hsite p

/-- The absolute zero Fourier coefficient of the physical mean is no
longer a hypothesis. The bound is supplied by the cap on both faces. -/
def CostlySpectralLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ)
    (l : Direct.List) (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ r : ℕ, ∀ η : ℝ, 0 < η → ∃ᶠ u in atTop,
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).CostlySpectral (terminalFace a)
            (expense m' (sourceExponent m')) J (l.probe r) u n η

omit [StandardBorelSpace Ω] in
theorem CostlySpectralLimit.lift (hA : 0 ≤ A)
    (h : CostlySpectralLimit W φ m A x₀ Cₘ J l hB d₀) :
    CostlyLiftLimit W φ m A x₀ Cₘ J l hB d₀ := by
  intro r η hη
  refine (h r _ (half_pos hη)).mono fun u hu => ?_
  filter_upwards [hu] with b hb
  filter_upwards [hb] with B hB'
  have ht := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (48*A*‖(l.probe r).asLp‖^2 / (η/2)))
  filter_upwards [hB',ht] with n hn hn'
  intro a i c Gₐ M' hsite p j hj hj' e hu' hcost
  let d := p.interior.phiPlane p.lower p.upper p.matrix
  let k := j-(u+1)
  have hk : k < a.grid.k := (Nat.sub_le _ _).trans_lt hj'
  intro k' hk' S hs
  have he := hn a i c Gₐ M' hsite p j hj hj' e hu' hcost hs
  refine d.raw_spectral hk hη.le ?_ he
  let v := d.testLift j e (l.probe r)
  have hv : ‖v‖ ≤ ‖(l.probe r).asLp‖ :=
    (d.testWindow j e (Classical.arbitrary (Space Ω))).lift_norm _
  refine (p.physical_drift hsite hA ((Nat.sub_le j (u+1)).trans_lt hj) hk v).trans
    (add_le_add_left ?_ _)
  have hp : (0:ℝ) < n := a.pos
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by positivity : 0 ≤ 48*A/n)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm (η/2)]
  exact (div_le_iff₀ (half_pos hη)).mp hn'

def CostlyVariationLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ : ℝ)
    (l : Direct.List) (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ r : ℕ, ∀ η : ℝ, 0 < η → ∃ᶠ u in atTop,
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).CostlyVariation (terminalFace a)
            (expense m' (sourceExponent m')) (l.probe r) u n η



theorem ModeLimit.costly_spectral (hJ : 0 ≤ J)
    (h : ModeLimit W φ m A x₀ Cₘ J hB d₀)
    (hV : CostlyVariationLimit W φ m A x₀ Cₘ l hB d₀) :
    CostlySpectralLimit W φ m A x₀ Cₘ J l hB d₀ := by
  intro r ε hε
  let f := l.probe r
  let η := ε/(4*(‖f.asLp‖^2+1))
  have hη : 0 < η := by unfold η; positivity
  have he : 2*η*‖f.asLp‖^2 ≤ ε/2 := by
    have hh : η*(4*(‖f.asLp‖^2+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hη]
  obtain ⟨C,hC,hMode⟩ := h η hη
  obtain ⟨M,hM⟩ := PhiPlane.test_period f
  have ht : Tendsto (fun u : ℕ => C*‖f.asLp‖ * (TestingScale.energy f/(1+q.setup.g)^u))
      atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < 1+q.setup.g from lt_add_of_pos_right _ q.setup.ratio)).inv_tendsto_atTop
    simpa only [div_eq_mul_inv,mul_zero] using
      (hh.const_mul (TestingScale.energy f)).const_mul (C*‖f.asLp‖)
  refine ((hV r ε hε).and_eventually (ht.eventually
    (ge_mem_nhds (half_pos hε)))).mono ?_
  rintro u ⟨hu,hu'⟩
  filter_upwards [hMode,hu] with b hb hb'
  filter_upwards [hb,hb'] with B hB' hB''
  filter_upwards [hB',hB'',tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((M:ℝ)/β))] with n hn hn' hN
  intro a i c Gₐ M' hsite p
  refine PhiPlane.costly_modes_spectral _ (Selection.family hB d₀ b m).moving hJ hη hC hM hN
    ?_ (hn a i c Gₐ M' hsite p) (hn' a i c Gₐ M' hsite p)
  exact (add_le_add he hu').trans_eq (add_halves ε)

end Delayed
end Critical.Shield.Prescribed
