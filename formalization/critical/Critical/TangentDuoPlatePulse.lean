import Critical.TangentDuoPanelSingle
import Critical.SpatialRestartWeighted
import Critical.SpatialRestartScore

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePlatePulseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace PlatePulse
open Tangent.Match TwoLoop.Return.Difference Shot.Backheat Room Even Even.Pieces Board
open scoped ENNReal
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))
local instance routePlatePulseVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable [StandardBorelSpace Ω]
variable {b : Contact (ℕ → Ω) β} {T : (ℕ → Ω) → Op} {S : Set (ℕ → Ω)}
  {σ a₁ a₂ ρ ε c : ℝ}

attribute [local fun_prop] continuous_physicalHeatVector

/-- The measured response on a safe set, normalized by the size of the
driving direction. The two moment bounds apply to the same joint version. -/
structure View (P : ProbabilityMeasure Ω) (b : Contact (ℕ → Ω) β) (T : (ℕ → Ω) → Op)
    (S : Set (ℕ → Ω)) (σ a₁ a₂ : ℝ) where
  read : (PT) → (ℕ → Ω) → ℝ
  joint : Measurable (Function.uncurry read)
  actual : ∀ᵐ z ∂(Seed.product P : Measure (ℕ → Ω)), ∀ t,
    read t z = S.indicator (fun z => ‖Reading.report b.positive (T z) t‖ / σ) z
  low : ∀ t, Bound (Seed.product P : Measure (ℕ → Ω)) 128 (read t) a₁
  high : ∀ t, Bound (Seed.product P : Measure (ℕ → Ω)) 256 (read t) a₂

omit [StandardBorelSpace Ω] in
theorem view (hs : 0 < σ) (hm : MeasurableSet S)
    (h : AEStronglyMeasurable T ((ν₀).restrict S))
    (hlow : ∀ t, Capped ((ν₀).restrict S) 128
      (fun z => Reading.report b.positive (T z) t) (a₁*σ))
    (hhigh : ∀ t, Capped ν₀ 256
      (fun z => Reading.report b.positive (T z) t) (a₂*σ)) :
    Nonempty (View P b T S σ a₁ a₂) := by
  have hT : AEStronglyMeasurable (S.indicator T) ν₀ :=
    (aestronglyMeasurable_indicator_iff hm).mpr h
  let V := hT.mk (S.indicator T)
  let f (z : Op × (PT)) := ‖Reading.report b.positive z.1 z.2‖ / σ
  have hf : Continuous f := by
    unfold f Reading.report physicalHeatSmoothedKernel
    fun_prop
  let Y (t : PT) (z : ℕ → Ω) := f (V z,t)
  have hy : Measurable (Function.uncurry Y) := by
    have hu : Measurable V := hT.stronglyMeasurable_mk.measurable
    exact hf.measurable.comp ((hu.comp measurable_snd).prodMk measurable_fst)
  have he : ∀ᵐ z ∂ν₀, ∀ t,
      Y t z = S.indicator (fun z => ‖Reading.report b.positive (T z) t‖ / σ) z := by
    filter_upwards [hT.ae_eq_mk] with z hz
    intro t
    change f (V z,t) = _
    change S.indicator T z = V z at hz
    rw [←hz]
    by_cases hE : z ∈ S
    · rw [Set.indicator_of_mem hE,Set.indicator_of_mem hE]
    simp [Set.indicator,hE,f,Reading.report,physicalHeatSmoothedKernel]
  have hY (t : PT) : AEStronglyMeasurable (Y t) ν₀ :=
    (hy.comp measurable_prodMk_left).aestronglyMeasurable
  have hvalue (t : PT) {n : ℕ} {a : ℝ}
      (hv : Capped ((ν₀).restrict S) n
        (fun z => Reading.report b.positive (T z) t) (a*σ)) : Bound ν₀ n (Y t) a := by
    obtain ⟨Z,hZ,hz⟩ := hv
    have hg := ((hZ.indicator hm).norm.scale σ⁻¹)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le),←div_eq_inv_mul,mul_div_cancel_right₀ _ hs.ne'] at hg
    refine hg.major (hY t) ?_
    filter_upwards [he,(ae_restrict_iff' hm).mp hz] with z h₁ h₂
    rw [h₁ t,smul_eq_mul,←div_eq_inv_mul]
    by_cases hE : z ∈ S
    · rw [indicator_of_mem hE,indicator_of_mem hE]
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hs.le),
        Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hs.le)]
      exact div_le_div_of_nonneg_right ((h₂ hE).trans (Real.le_norm_self _)) hs.le
    simp [hE]
  exact ⟨⟨Y,hy,he,fun t => hvalue t (hlow t),
    fun t => hvalue t ((hhigh t).mono_measure Measure.restrict_le_self)⟩⟩

/-- Resampling outside the ball can only change a response by the
prescribed amount when both histories are safe. -/
def Close (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (b : Contact (ℕ → Ω) β) (T : (ℕ → Ω) → Op) (S : Set (ℕ → Ω))
    (σ ρ ε : ℝ) : Prop :=
  ∀ (t : PT) x, dist t.2 x ≤ ρ/10 →
    Capped ((twins W (Metric.closedBall x ρ)).restrict (S ×ˢ S)) 128
      (fun z => Reading.report b.positive (T z.1) t - Reading.report b.positive (T z.2) t) (ε*σ)

theorem View.spaces (hp : View P b T S σ a₁ a₂)
    (h : Close W b T S σ ρ ε) (q' : Seed.Cover ((2/5*ρ)/4))
    (hσ : 0 < σ) (hm : MeasurableSet S)
    (hs : (ν₀).real Sᶜ ≤ Real.exp (-256*c)) :
    ∃ u : Slotted W ρ a₁ a₂ (ε+4*a₂*Real.exp (-c)) hp.read,
      ∃ e : Fin q'.n → Fin u.n, ∀ t, u.key t = e (q'.label t.2) := by
  refine ⟨⟨q'.n,q'.center,fun t => q'.label t.2,q'.meas.comp measurable_snd,
    hp.joint,hp.low,hp.high,?_⟩,id,fun _ => rfl⟩
  intro t
  let x := q'.center (q'.label t.2)
  obtain ⟨Z,hZ,hz⟩ := h t x ((q'.near _).trans_eq (by ring))
  let μ := twins W (Metric.closedBall x ρ)
  have f : MeasurePreserving Prod.fst μ ν₀ := Twin.first _ _
  have g : MeasurePreserving Prod.snd μ ν₀ := Twin.second _ _
  refine Twin.coupled_bound f g (hp.high t) hm hs ?_
  have hq := hZ.scale σ⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),←div_eq_inv_mul,mul_div_cancel_right₀ _ hσ.ne'] at hq
  refine ⟨_,hq,?_⟩
  filter_upwards [hz,ae_restrict_mem (hm.prod hm),
    ae_restrict_of_ae (f.quasiMeasurePreserving.ae hp.actual),
    ae_restrict_of_ae (g.quasiMeasurePreserving.ae hp.actual)] with z hz ht h₁ h₂
  rw [h₁ t,h₂ t,indicator_of_mem ht.1,indicator_of_mem ht.2,←sub_div,norm_div,
    smul_eq_mul,Real.norm_of_nonneg hσ.le,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right
    ((Real.norm_eq_abs _).le.trans ((abs_norm_sub_norm_le _ _).trans hz)) hσ.le

theorem View.rms
    (hp : View P b T S σ a₁ a₂) (h : Close W b T S σ ρ ε) (hσ : 0 < σ) (hm : MeasurableSet S) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real Sᶜ ≤ Real.exp (-256*c)) {R : ℝ} (hR : 0 ≤ R)
    (π : Measure (PT)) [IsFiniteMeasure π] (x : UnitTorus)
    (hπ : ∀ᵐ t ∂π, dist t.2 x ≤ R*((2/5*ρ)/4)) :
    Allowance W ρ 128 (fun z => spatialRMS π (fun t => hp.read t z))
      ((2*R+5)^4 * (Real.sqrt (π.real univ)*a₁))
      ((2*R+5)^4 * (Real.sqrt (π.real univ)*a₂)) 0
      (Real.sqrt (π.real univ)*(ε+4*a₂*Real.exp (-c))) := by
  obtain ⟨q'⟩ := Seed.cover (show 0 < (2/5*ρ)/4 by positivity)
  obtain ⟨u,e,he⟩ := hp.spaces h q' hσ hm hs
  obtain ⟨J,hJ,hj⟩ := cluster_count q' (show 0 < 2/5*ρ by positivity) (show (2/5*ρ)/4 ≤ 1 by linarith) x hR e
  have hh : ∀ᵐ t ∂π, u.key t ∈ J := hπ.mono fun t ht => by rw [he]; exact hj _ ht
  exact (u.rms J hh).mono
    (mul_le_mul_of_nonneg_right hJ (mul_nonneg (Real.sqrt_nonneg _) (hp.low (0,0)).pos))
    (mul_le_mul_of_nonneg_right hJ (mul_nonneg (Real.sqrt_nonneg _) (hp.high (0,0)).pos))
    le_rfl le_rfl

def View.sum  (hp : View P b T S σ a₁ a₂) (x : UnitTorus)
    (r κ : ℝ) (z : ℕ → Ω) :=
  tapered (pairVol) (probeFee x r κ) (fun t => hp.read t z)

/-- The short-radius response needs a polynomial number of local balls.
The cost of projecting onto the balls is controlled by one RMS bound. -/
theorem View.weighted
    (hp : View P b T S σ a₁ a₂) (h : Close W b T S σ ρ ε) (hσ : 0 < σ) (hm : MeasurableSet S) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real Sᶜ ≤ Real.exp (-256*c)) (he : 0 ≤ ε)
    (x : UnitTorus) {R r κ u : ℝ} (hR : 0 < R) (hr' : 0 < r) (hκ : 0 < κ)
    (hu : 0 ≤ u) (hv : R*r ≤ u*((2/5*ρ)/4)) :
    Allowance W ρ 128 (hp.sum x r κ)
      ((2*u+5)^4 * ((2*(R*r))^4*a₁))
      ((2*u+5)^4 * ((2*(R*r))^4*a₂)) 0
      ((2*(R*r))^4*(ε+4*a₂*Real.exp (-c))+Real.exp (-(2*κ/3)*R)*a₂) := by
  let S := probeWindow x (R*r)
  have ht : MeasurableSet S := probeWindow_meas x
  have hh : ∀ᵐ t ∂(pairVol).restrict S, dist t.2 x ≤ u*((2/5*ρ)/4) := by
    exact (ae_restrict_mem ht).mono (fun t h => (Metric.mem_ball.mp h.2).le.trans hv)
  have hb := hp.rms h hσ hm hρ hr hs hu ((pairVol).restrict S) x hh
  have hz := hb.tapered ht (probeFee_upper x hr' hκ)
    (Real.exp_pos (-(2*κ/3)*R)).le (probeFee_tail x hr' hκ)
    hp.joint (hp.high (0,0)).pos (fun t => (hp.high t).limit (by decide : 128 ≤ 256))
  have hm := probeWindow_mass x (mul_pos hR hr')
  have hs₀ : Real.sqrt ((pairVol).real univ) = 1 := by simp
  rw [hs₀,one_mul] at hz
  have ha := (hp.high (0,0)).pos
  refine hz.mono ?_ ?_ le_rfl ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (hp.low (0,0)).pos)
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (hp.high (0,0)).pos)
      (by positivity)
  · exact add_le_add (mul_le_mul_of_nonneg_right hm (by positivity)) le_rfl

omit [StandardBorelSpace Ω] in
theorem View.sum_eq  (hp : View P b T S σ a₁ a₂) (hσ : 0 < σ) :
    ∀ᵐ z ∂ν₀, z ∈ S → ∀ (x : UnitTorus) (r κ : ℝ),
      hp.sum x r κ z = (b.S^3/σ) *
        Real.sqrt (Shot.Thermal.energy (Shot.warm_pos b.positive)
          (T z) (taperLeg x r κ) (taperLeg x r κ)) := by
  filter_upwards [hp.actual] with z hz h x r κ
  unfold View.sum
  simp_rw [hz,Set.indicator_of_mem h]
  exact report_tapered b.positive _ x r κ hσ

open Shot.Thermal

omit [StandardBorelSpace Ω] in
theorem View.relay
    (hp : View P b T S σ a₁ a₂) (hσ : 0 < σ) (v : State)
    (U : (ℕ → Ω) → Op) (hT : ∀ z, T z = Shot.sandwich b z v (U z))
    (a : Contact (ℕ → Ω) β) (V : (ℕ → Ω) → Op)
    (heq : a.b.ref.D = b.b.ref.D) {θ₁ : ℝ} (ha : a.S ≤ θ₁) {L κ r γ : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hκ : 0 < κ)
    (hγ : 0 ≤ γ) :
    let D := L*A/b.S^2
    let E := Real.exp (-(γ*A^2))
    ∀ᵐ z ∂ν₀, z ∈ S →
      ∀ (Z : ℝ), b.S*‖T z‖ ≤ σ*Z →
      ∀ (x : UnitTorus) (p : PT), dist p.1 x ≤ r → dist p.2 x ≤ r →
        (∀ y ∈ ({p.1,p.2} : Set UnitTorus),
          ∃ f, LocalLeg (Shot.warm_pos b.positive) f y r κ D ∧
            ‖Shot.returned a b z (Shot.normalPulse a y)-f‖ ≤ D*E) →
        ‖Reading.report a.positive (Shot.sandwich a z v (V z)) p‖ ≤
          σ*(pulsePrice θ₁ b.S L A κ * hp.sum x r κ z + pulseLoss θ₁ b.S L A γ * Z) +
          ‖Reading.jump a z (V z - U z) p‖ := by
  intro D E
  have he : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  filter_upwards [hp.sum_eq hσ] with z hz hs Z hZ x p h₁ h₂ hleg
  obtain ⟨f,hf,huf⟩ := hleg p.1 (by simp)
  obtain ⟨g,hg,hv⟩ := hleg p.2 (by simp)
  have hc := leg_perturb (Shot.warm_pos b.positive) hr hu hκ h₁ h₂ hf hg huf hv he (T z)
  have hs₀ : 0 < σ := hσ
  refine (relay_pair a b z heq v (V z)
    (U z) _ (T z) p rfl (hT z)).trans (add_le_add ?_ le_rfl)
  have he' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.positive.le ha 3) (sq_nonneg b.base)
  exact (mul_le_mul he' hc (norm_nonneg _) (mul_nonneg
    (pow_nonneg (a.positive.le.trans ha) 3) (sq_nonneg _))).trans (leg_price
    (a.positive.trans_le ha) b.positive hs₀ (Shot.Tariff.right b)
      (Real.sqrt_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (hz hs x r κ) hZ)


/- The exponentially weighted norm controls the compact energy used by
the local derivative estimates throughout a prescribed neighbourhood. -/
omit [StandardBorelSpace Ω] in
theorem local_weight {t r κ R D : ℝ} (ht : 0 < t) (U : Op) {x y : UnitTorus}
    (hr : 0 < r) (hk : 0 < κ) (hR : 0 < R)
    (hy : dist y x + 4*R ≤ D*r) :
    Real.sqrt (localEnergy ht U y R) ≤
      Real.exp (2*D*κ)*Real.sqrt (Shot.Thermal.energy ht U (taperLeg x r κ) (taperLeg x r κ)) := by
  let c := LocalAverage.cutoff y (2*R)
  let a := taperLeg x r κ
  let d := Real.exp (D*κ)
  have hc (z : UnitTorus) : (c z)^2 ≤ (d * Real.exp (a z))^2 := by
    refine pow_le_pow_left₀ (LocalAverage.cutoff_range _ _ _).1 ?_ 2
    by_cases hz : 4*R < dist z y
    · have h₀ : c z = 0 := LocalAverage.cutoff_off y (by positivity) z (by linarith)
      rw [h₀]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    refine (LocalAverage.cutoff_range _ _ _).2.trans ?_
    change 1 ≤ Real.exp (D*κ) * Real.exp (-(κ/r)*(2*dist z x/3))
    rw [← Real.exp_add,Real.one_le_exp_iff,neg_mul,←sub_eq_add_neg,sub_nonneg,
      div_mul_eq_mul_div,div_le_iff₀ hr]
    calc
      _ ≤ κ*(D*r) := mul_le_mul_of_nonneg_left (by
        linarith only [dist_triangle z y x,hy,hz,dist_nonneg (x:=z) (y:=x)]) hk.le
      _ = _ := by ring
  let K := physicalHeatSmoothedKernel ht U
  have hf : Integrable (fun p : PT => (c p.1)^2 * ((c p.2)^2 * ‖K p‖^2)) (pairVol) :=
    (((c.continuous.comp continuous_fst).pow 2).mul
      (((c.continuous.comp continuous_snd).pow 2).mul
        ((continuous_physicalHeatSmoothedKernel ht U).norm.pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun p : PT => Shot.Thermal.fee a a p * ‖K p‖^2) (pairVol) :=
    ((fee_cont a a).mul
      ((continuous_physicalHeatSmoothedKernel ht U).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show 2*D*κ = D*κ + D*κ by ring,Real.exp_add]
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (energy_nn ht U a a),Shot.Thermal.energy,← integral_const_mul]
  apply integral_mono hf (hg.const_mul _)
  intro p
  refine (mul_le_mul (hc _) (mul_le_mul_of_nonneg_right (hc _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  unfold Shot.Thermal.fee d
  ring

/-- Dimensionless energy. Its weighted and compact versions both have
the scale of a point reading, with no factor exponential in the cutoff. -/
def View.density (hp : View P b T S σ a₁ a₂) (x : UnitTorus)
    (r κ : ℝ) (z : ℕ → Ω) := (b.S^2)⁻¹ * hp.sum x r κ z

omit [StandardBorelSpace Ω] in
theorem View.compact_cost (hp : View P b T S σ a₁ a₂) (hσ : 0 < σ) :
    ∀ᵐ z ∂ν₀, z ∈ S → ∀ {r κ R D u : ℝ} {x y : UnitTorus},
      0 < r → 0 < κ → 0 < R → dist y x + 4*R ≤ D*r → 0 ≤ u →
      u*Real.sqrt (localEnergy (Shot.warm_pos b.positive) (T z) y R) ≤
        σ*((u/b.S)*Real.exp (2*D*κ) * hp.density x r κ z) := by
  filter_upwards [hp.sum_eq hσ] with z hz hs r κ R D u x y hr hk hR hy hu
  refine (mul_le_mul_of_nonneg_left (local_weight (Shot.warm_pos b.positive)
    (T z) hr hk hR hy) hu).trans_eq ?_
  unfold View.density
  rw [hz hs]
  have hb := b.positive
  field_simp
  ring

theorem View.density_cost (hp : View P b T S σ a₁ a₂)
    (h : Close W b T S σ ρ ε) (hσ : 0 < σ) (hm : MeasurableSet S)
    (hρ : 0 < ρ) (hr : ρ/4 ≤ 1) (hs : (ν₀).real Sᶜ ≤ Real.exp (-256*c)) (he : 0 ≤ ε)
    (x : UnitTorus) {R r κ u : ℝ} (hR : 0 < R) (hr' : 0 < r) (hκ : 0 < κ)
    (hu : 0 ≤ u) (hv : R*r ≤ u*((2/5*ρ)/4)) :
    let V := (2*(R*r))^4/b.S^2
    Allowance W ρ 128 (hp.density x r κ)
      ((2*u+5)^4 * (V*a₁)) ((2*u+5)^4 * (V*a₂)) 0
      (V*(ε+4*a₂*Real.exp (-c))+Real.exp (-(2*κ/3)*R)*a₂/b.S^2) := by
  intro V
  have hc : 0 ≤ (b.S^2)⁻¹ := by positivity
  obtain ⟨F,Q,hF,hQ,hb⟩ := hp.weighted h hσ hm hρ hr hs he x hR hr' hκ hu hv
  have hf := hF.scale hc
  have hq := hQ.scale ((b.S^2)⁻¹)
  rw [Real.norm_of_nonneg hc] at hq
  rw [mul_zero] at hf
  unfold V
  rw [show ∀ l : ℝ, (2*u+5)^4 * ((2*(R*r))^4/b.S^2*l) =
      (b.S^2)⁻¹ * ((2*u+5)^4 * ((2*(R*r))^4*l)) from fun _ => by ring,
      show (2*u+5)^4 * ((2*(R*r))^4/b.S^2*a₂) =
      (b.S^2)⁻¹ * ((2*u+5)^4 * ((2*(R*r))^4*a₂)) by ring,
      show (2*(R*r))^4/b.S^2*(ε+4*a₂*Real.exp (-c))+Real.exp (-(2*κ/3)*R)*a₂/b.S^2 =
        (b.S^2)⁻¹ * ((2*(R*r))^4*(ε+4*a₂*Real.exp (-c))+Real.exp (-(2*κ/3)*R)*a₂) by ring]
  refine ⟨_,_,hf,hq,?_⟩
  filter_upwards [hb] with z hz
  simp only [View.density,smul_eq_mul,norm_mul,Real.norm_of_nonneg hc,← mul_add]
  exact mul_le_mul_of_nonneg_left hz hc

end PlatePulse
end Gauge
end Critical.Shield.Method.Vary


