import Critical.SpatialRestartGreenWeight
import Critical.TangentThermalMoment
import Critical.TangentSlotPulseFree
import Critical.AnnulusEvenCap
import Critical.TangentDuoChange
import Critical.TangentSlotPulseLens
import Critical.TangentSlotReturn

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.FlatBoard.Slab
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance slabKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Board Tangent.Even
local notation "μ₀" => (volume : Measure UnitTorus)

section
variable {t : ℝ} (ht : 0 < t) (x : UnitTorus)

def source : Fn := ⟨fun y => ‖(physicalHeatKernelContinuous (L:=1) t ht).curry x y‖,
    ((physicalHeatKernelContinuous (L:=1) t ht).curry x).continuous.norm⟩

theorem source_nn (u : UnitTorus) : 0 ≤ source ht x u := norm_nonneg ((physicalHeatKernelContinuous (L:=1) t ht).curry x u)

theorem source_mass : (∫ u, source ht x u ∂μ₀) = 1 := by
  have he (u : UnitTorus) : source ht x u = compactTorusHeat4 1 t (u-x) := by
    change ‖((compactTorusHeat4 1 t (x-u)):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 1 t (x-u) from periodHeat4Real_nonneg _ _ _),
      show x-u = -(u-x) by abel,compactTorusHeat4_even]
  simp only [he,sub_eq_add_neg]
  exact (integral_add_right_eq_self (compactTorusHeat4 1 t) (-x)).trans (compactTorusHeat4_mass 1 ht)

def volumeProfile (r κ : ℝ) (u : UnitTorus) :=
  r^4*source ht x u + Real.exp (Decay.radial x r κ u)^2

theorem volume_pos (u : UnitTorus) : 0 < volumeProfile ht x r κ u :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (source_nn ht x u)) (by positivity)

/-- The extra heat density allows the delay between the two times to
approach zero, with the same bound on the integral of the weight. -/
def blend (r κ : ℝ) : Fn :=
  ⟨fun u => Real.log (volumeProfile ht x r κ u)/2,by
    have hc : Continuous (volumeProfile ht x r κ) := by unfold volumeProfile; fun_prop
    exact (hc.log (fun u => (volume_pos ht x u).ne')).div_const _⟩

theorem blend_sq (u : UnitTorus) :
    Real.exp (blend ht x r κ u)^2 = volumeProfile ht x r κ u := by
  change Real.exp (Real.log (volumeProfile ht x r κ u) / 2)^2 = _
  rw [sq,← Real.exp_add,add_halves,Real.exp_log (volume_pos ht x u)]

theorem blend_mass (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ) :
    mass (blend ht x r κ) ≤ (1+radialCost hk)*r^4 := by
  have h₁ : Integrable (source ht x) (μ₀) :=
    (source ht x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun u => Real.exp (Decay.radial x r κ u)^2) (μ₀) :=
    ((Decay.radial x r κ).continuous.rexp.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [mass,blend_sq,volumeProfile]
  rw [integral_add (h₁.const_mul _) h₂,integral_const_mul,source_mass,mul_one,add_mul,one_mul]
  exact add_le_add le_rfl (radial_mass hk hr hu x)

theorem blend_heat (hr : 0 < r) :
    ‖Decay.weight (-blend ht x r κ) (physicalHeatVector ht x)‖ ≤ 1/r^2 := by
  have h₁ : Integrable (source ht x) (μ₀) :=
    (source ht x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← complexL2_integral_norm_sq,div_pow,one_pow,← pow_mul,show 2*2=4 by decide]
  conv_rhs => lhs; rw [← source_mass ht x]
  rw [← integral_div]
  refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow (p:=2) (by decide)) (h₁.div_const _) ?_
  filter_upwards [weight_eval (-blend ht x r κ) (physicalHeatVector ht x),
    eventuallyEq_physicalHeatVector ht x] with u hu hv
  rw [hu,hv,ContinuousMap.neg_apply,mul_pow,Real.exp_neg,inv_pow,blend_sq]
  change (volumeProfile ht x r κ u)⁻¹ * (source ht x u)^2 ≤ source ht x u / r^4
  rw [inv_mul_le_iff₀ (volume_pos ht x u),← mul_div_assoc,le_div_iff₀ (by positivity : 0 < r^4)]
  refine le_trans (le_of_eq (show source ht x u^2 * r^4 = r^4*source ht x u * source ht x u by ring)) ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (source_nn ht x u)

theorem blend_weight (f : UV) :
    ‖Decay.weight (-blend ht x r κ) f‖ ≤ ‖Decay.weight (screeningDistanceWeight x r κ) f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← complexL2_integral_norm_sq,← complexL2_integral_norm_sq]
  refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow (p:=2) (by decide))
    ((Lp.memLp _).integrable_norm_pow (p:=2) (by decide)) ?_
  filter_upwards [weight_eval (-blend ht x r κ) f,
    weight_eval (screeningDistanceWeight x r κ) f] with u hu hv
  rw [hu,hv,mul_pow,mul_pow,ContinuousMap.neg_apply,Real.exp_neg,inv_pow,blend_sq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hn := inv_anti₀ (sq_pos_of_pos (Real.exp_pos (Decay.radial x r κ u)))
    (show Real.exp (Decay.radial x r κ u)^2 ≤ volumeProfile ht x r κ u from
      le_add_of_nonneg_left (mul_nonneg (by positivity) (source_nn ht x u)))
  simpa only [Decay.radial,ContinuousMap.neg_apply,Real.exp_neg,inv_pow,inv_inv] using hn

end

section
open Alarm.Thermal Force
theorem exposed_leg {η : ℝ} (hc : 0 ≤ C) (hη : 0 < η) :
    ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ {l s : ℝ}, Slender l → radiusTime s ≤ radiusTime l →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {x : UnitTorus} {u : UnitTorusL2},
    Alarm.Thermal.Profile u x (Real.exp l) (C/radiusTime l) η →
      LocalLeg (show 0 < radiusTime s/16 by have := Alarm.Mass.pos s; positivity)
        ((Screen.corr (matrixHeat G hG) (radiusTime l) -
          Screen.corr (matrixHeat G hG) (radiusTime s)) u) x (Real.exp l) κ (B/radiusTime s^2) := by
  obtain ⟨A,δ,hA,hδ,ha⟩ := heat_leg hη
  let k := δ
  have hk : 0 < k := hδ
  have h₂ : k ≤ δ := le_rfl
  let T := Alarm.Thermal.factor k (16*δ)*A*C
  have ht : 0 ≤ T := mul_nonneg (mul_nonneg (Alarm.Thermal.factor_pos
    (by linarith only [hδ,h₂])).le hA) hc
  refine ⟨T+T,k,by positivity,hk,?_⟩
  intro l s hs hy G hG x u hu
  have hv := Alarm.Mass.pos s
  have hw : Real.exp s ≤ Real.exp l :=
    le_of_sq_le_sq hy (Real.exp_pos _).le
  have hz : Slender s := ⟨hw.trans hs.1,(mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*Real.pi)).trans hs.2⟩
  have hp : 0 < radiusTime s/16 := by positivity
  have hh₁ := ha hs hG hk h₂ hp (by linarith only [hy]) le_rfl hs.1 hu
  have hh₂ := ha hz hG hk h₂ hp le_rfl hw hs.1 hu
  rw [ContinuousLinearMap.sub_apply]
  refine leg_le (leg_sub hh₁ hh₂) ?_
  have hi {b : ℝ} : Alarm.Thermal.factor k (16*δ)*(A*Real.exp l^2*(C/radiusTime l)/b^2) = T/b^2 := by
    have := Alarm.Mass.pos l
    change Alarm.Thermal.factor k (16*δ)*(A*radiusTime l*(C/radiusTime l)/b^2) = _
    rw [show A*radiusTime l*(C/radiusTime l) = A*C by field_simp; ring]
    unfold T
    ring
  rw [hi,hi,add_div]
  exact add_le_add (div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_left₀ hv.le hy 2)) le_rfl

open Shot
theorem exposed_price {B : ℝ} (hd : 0 < β) (hB : 0 ≤ B) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ {Z : Type} [MeasurableSpace Z]
      (a b : Contact Z β) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      a.a = matrixHeat G hG → b.a = a.a →
      Slender (-a.s) → b.S ≤ a.S →
      ∀ (z : Z), Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B →
      ∀ x : UnitTorus, LocalLeg (warm_pos b.positive)
        ((a.a.L a.s - b.a.L b.s) (a.G z (normalPulse a x))) x (Real.exp (-a.s)) κ (C/b.S^2) := by
  obtain ⟨D,γ,hD,hγ,h⟩ := Alarm.warm_shell hd hB
  obtain ⟨C,κ,hC,hκ,hf⟩ := exposed_leg hD.le hγ
  refine ⟨C,κ,hC,hκ,?_⟩
  intro Y _ a b G hG ha hb hs ht z hp x
  let p := a.medium hG z ha (show a.S = Real.exp (-a.s)^2 from rfl)
  have hu : a.S ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hs.1
  have ht' := Tangent.Reading.base_lower a hu
  have h₀ := h (Real.exp_pos _) hs.1 hs.2 (warm_pos a.positive) rfl hG p hp a.base_pos ht' x
  have hr : Alarm.Thermal.Profile (a.G z (normalPulse a x)) x (Real.exp (-a.s)) (D/a.S) γ := by
    rw [show D/a.S = D*(Real.exp (-a.s))⁻¹^2 by rw [div_eq_mul_inv, inv_pow]; rfl]
    refine ⟨h₀.2.1,?_⟩
    intro R hR
    obtain ⟨u,hu,hu'⟩ := h₀.2.2 R hR
    exact close_of_inside (show Inside (u : UnitTorusL2) x (R*Real.exp (-a.s)) from hu) hu'
  rw [←a.corr_eq,←b.corr_eq,hb,ha]
  exact hf (s:=-b.s) hs ht hG hr

end

section
open Shot

theorem blended {x : UnitTorus} {z : Y} (hl : b.S < a.S) (hu : a.S ≤ 1)
    (hf : LocalLeg (warm_pos b.positive)
      ((a.a.L a.s - b.a.L b.s) (a.G z (normalPulse a x))) x (Real.exp (-a.s)) κ (C/b.S^2)) :
    ∃ f : UV, ‖Decay.weight (-blend (show 0 < (a.S-b.S)/16 by exact div_pos (sub_pos.mpr hl) (by norm_num)) x (Real.exp (-a.s)) κ) f‖
      ≤ (2+C)/b.S^2 ∧ torusFourierHeat (b.S/16) (warm_pos b.positive).le f = chilled a b x z := by
  obtain ⟨u,hu',he⟩ := hf
  have ha := a.positive
  have hb := b.positive
  have ht : 0 < (a.S-b.S)/16 := div_pos (sub_pos.mpr hl) (by norm_num)
  let f := ((a.base⁻¹:ℝ):ℂ) • physicalHeatVector ht x
  let ψ := blend ht x (Real.exp (-a.s)) κ
  refine ⟨f-u,?_,?_⟩
  · have hi : ‖((a.base⁻¹:ℝ):ℂ)‖ ≤ 2/a.S := by
      rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr a.base_pos.le),
        le_div_iff₀ ha,inv_mul_le_iff₀ a.base_pos,mul_comm a.base]
      exact Reading.base_lower a hu
    have hh : ‖Decay.weight (-ψ) f‖ ≤ 2/b.S^2 := by
      unfold f
      rw [map_smul,norm_smul]
      have h₀ : ‖Decay.weight (-ψ) (physicalHeatVector ht x)‖ ≤ 1/a.S :=
        blend_heat ht x (Real.exp_pos _)
      refine (mul_le_mul hi h₀ (norm_nonneg _) (by positivity)).trans ?_
      rw [div_mul_div_comm,mul_one,← sq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hb.le hl.le 2)
    rw [map_sub,add_div]
    exact (norm_sub_le _ _).trans (add_le_add hh ((blend_weight ht x u).trans hu'))
  rw [map_sub,chilled,he,normalPulse]
  congr 1
  unfold f
  rw [map_smul,physicalHeatVector_add (warm_pos b.positive) ht]
  congr 2
  ring

def passive (a b : Contact Y β) (z : Y) (T : Op) (p : PT) :=
  ((a.S^3*b.base^2:ℝ):ℂ)*⟪chilled a b p.1 z,T (chilled a b p.2 z)⟫_ℂ

theorem passive_le (hl : b.S < a.S) (hu : a.S ≤ 1)
    (z : Y) (hf : ∀ x : UnitTorus, LocalLeg (warm_pos b.positive)
      ((a.a.L a.s - b.a.L b.s) (a.G z (normalPulse a x))) x (Real.exp (-a.s)) κ (C/b.S^2))
    (T : Op) (p : PT) :
    let ψ := fun x => blend (show 0 < (a.S-b.S)/16 by exact div_pos (sub_pos.mpr hl) (by norm_num)) x (Real.exp (-a.s)) κ
    ‖passive a b z T p‖ ≤ (a.S^3*b.base^2)*((2+C)/b.S^2)^2*
      Real.sqrt (Shot.Thermal.energy (warm_pos b.positive) T (ψ p.1) (ψ p.2)) := by
  intro ψ
  obtain ⟨f,hf₁,he₁⟩ := blended hl hu (hf p.1)
  obtain ⟨g,hg₂,he₂⟩ := blended hl hu (hf p.2)
  have ht := weighted_pair (warm_pos b.positive) T (ψ p.1) (ψ p.2)
    (Decay.weight (-ψ p.1) f) (Decay.weight (-ψ p.2) g)
  dsimp only at ht
  rw [Green.weight_reverse,Green.weight_reverse,he₁,he₂] at ht
  have := a.positive
  rw [passive,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_assoc (a.S^3*b.base^2)]
  refine mul_le_mul_of_nonneg_left (ht.trans ?_) (by positivity)
  exact (mul_le_mul hf₁ (mul_le_mul_of_nonneg_left hg₂ (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hf₁)).trans_eq (by ring)

end

section
open Shot
variable {μ : Measure Y} [IsFiniteMeasure μ] {T : Y → Op}

omit [IsFiniteMeasure μ] in
theorem warm_read (hT : AEStronglyMeasurable T μ)
    (hy : ∀ q : PT, Capped μ 128 (fun z => Reading.report b.positive (T z) q) D) :
    ∀ q : PT, Bound μ 128
      (fun z => b.S^3 * ‖physicalHeatSmoothedKernel (warm_pos b.positive) (hT.mk T z) q‖) D := by
  intro q
  have he : Continuous (fun U : Op => b.S^3 * ‖physicalHeatSmoothedKernel (warm_pos b.positive) U q‖) :=
    continuous_const.mul (continuous_const.inner (continuous_id.clm_apply continuous_const)).norm
  refine Bound.major ((hy q).bound ?_) ?_ ?_
  · have hc : Continuous (fun U : Op => Reading.report b.positive U q) := by
      unfold Reading.report physicalHeatSmoothedKernel
      fun_prop
    exact hc.comp_aestronglyMeasurable hT
  · exact (he.comp_stronglyMeasurable hT.stronglyMeasurable_mk).aestronglyMeasurable
  · filter_upwards [hT.ae_eq_mk] with z hz
    rw [← hz,Real.norm_of_nonneg (mul_nonneg (pow_nonneg b.positive.le _) (norm_nonneg _)),
      Reading.report,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg b.positive.le _)]

theorem blend_price (a b : Contact Y β) (hD : 0 ≤ D) (hk : 0 < κ)
    (u v : Fn) (hu : mass u ≤ (1+radialCost hk)*a.S^2)
    (hv : mass v ≤ (1+radialCost hk)*a.S^2) :
    a.S^3*b.base^2*((2+C)/b.S^2)^2/b.S^3 * (Real.sqrt (mass u * mass v)*D) ≤
      ((2+C)^2*(1+radialCost hk))*(a.S/b.S)^5*D := by
  have hc := radialCost_nn hk
  have ha := a.positive
  have hb := b.positive
  have he : b.base ≤ b.S := by rw [b.base_eq]; linarith only [Real.add_one_le_exp (-b.S)]
  have hw : Real.sqrt (mass u*mass v) ≤ (1+radialCost hk)*a.S^2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [sq ((1+radialCost hk)*a.S^2)]
    exact mul_le_mul hu hv (mass_nn v) (by positivity)
  calc
    _ ≤ a.S^3*b.S^2*((2+C)/b.S^2)^2/b.S^3 * ((1+radialCost hk)*a.S^2*D) := by
      have := b.base_pos
      gcongr
    _ = _ := by field_simp; ring

theorem passive_moment (hl : b.S < a.S) (hu : Real.exp (-a.s) ≤ 1) (hk : 0 < κ)
    (hf : ∀ z : Y, ∀ x : UnitTorus, LocalLeg (warm_pos b.positive)
      ((a.a.L a.s - b.a.L b.s) (a.G z (normalPulse a x))) x (Real.exp (-a.s)) κ (C/b.S^2))
    (hT : AEStronglyMeasurable T μ)
    (hy : ∀ q : PT, Capped μ 128 (fun z => Reading.report b.positive (T z) q) D) (p : PT) :
    Capped μ 128 (fun z => passive a b z (T z) p)
      (((2+C)^2*(1+radialCost hk))*(a.S/b.S)^5*D) := by
  have hb := b.positive
  have ha := a.positive
  let ψ := fun x => blend (show 0 < (a.S-b.S)/16 by exact div_pos (sub_pos.mpr hl) (by norm_num)) x (Real.exp (-a.s)) κ
  have hψ (x : UnitTorus) : mass (ψ x) ≤ (1+radialCost hk)*a.S^2 := by
    refine (blend_mass _ x (Real.exp_pos _) hu hk).trans_eq ?_
    change _ = _*(Real.exp (-a.s)^2)^2
    rw [← pow_mul]
  have hD := (hy p).pos
  have hm := Shot.Thermal.moment (warm_pos hb) (ψ p.1) (ψ p.2) (by decide : (64:ℕ) ≠ 0)
    hT.stronglyMeasurable_mk (pow_nonneg hb.le 3) hD (warm_read hT hy)
  refine Capped.mono (hm.capped.weighted (by positivity : 0 ≤
    a.S^3*b.base^2*((2+C)/b.S^2)^2/b.S^3) ?_) (blend_price a b hD hk _ _ (hψ _) (hψ _))
  filter_upwards [hT.ae_eq_mk] with z hz
  rw [← hz,Real.norm_of_nonneg (by positivity),← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 3 hb.ne')]
  exact passive_le hl (pow_le_one₀ (Real.exp_pos _).le hu) z (hf z) (T z) p

end


end Critical.Shield.Method.Vary.Gauge.FlatBoard.Slab
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSlabQuietFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroSlabQuietSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSlabQuietBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)

theorem warm_identity (k : ℕ) (X : Column) (v : Input) (a : ℝ)
    (r : s.Shot y) (d : s.Shot t) (p : Ends) (z : Z₀) :
    let q := h.contact d.bound d.arc
    let o := h.contact r.bound r.arc
    let f := fun x z => returned q o z (normalPulse q x)
    Reading.report q.positive (b.earlierMark k X v a d z) p =
      ((q.S^3:ℝ):ℂ) * (b.earlierRead k X v a r (f p.1) (f p.2) z -
        pulseChange q (b.earlierJet k X v a (s.grid.firstFace y))
          (b.earlierJet k X v a (s.grid.firstFace t)) p z) := by
  intro q o f
  rw [report_normal q]
  exact congrArg (((q.S^3:ℝ):ℂ) * ·) (Shot.restart q o z
    (q.principal.trans o.principal.symm) v.2.1
    (b.earlierJet k X v a (s.grid.firstFace t) z)
    (b.earlierJet k X v a (s.grid.firstFace y) z)
    (normalPulse q p.1) (normalPulse q p.2))

variable {b}

theorem EarlierSize.warm_change (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hv : b.EarlierSize k X v a H c)
    (hil : i ≤ l)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends)
    {T γ : ℝ}
    (hp : ∀ z x, WarmLeg (h.contact hl ht) z x A T γ)
    (hμ : μ ≤ ν₀)
    (hr : ∀ᵐ z ∂μ, z ∈ h.safe l ∧
      Rest h i l p.2 (A^2*Real.exp t) z) :
    let q := h.contact hl ht
    Capped μ 128 (pulseChange q (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
      ((T/q.S)^2*Real.exp (-(γ*A^2))*(4*Real.exp (c*A)*H)) := by
  intro o
  obtain ⟨Y,hY,hy⟩ := (hv.2 l hl).sub (hv.2 i (hil.trans hl)) (by decide)
  have hc : 0 ≤ (T/o.S)^2*Real.exp (-(γ*A^2)) := by positivity
  have hb : 4*Real.exp (c*A)*H = 2*(Real.exp (c*A)*H) + 2*(Real.exp (c*A)*H) := by ring
  rw [hb]
  refine ((hY.capped.mono_measure hμ).weighted hc ?_)
  filter_upwards [hr,ae_mono hμ hy,ae_mono hμ
      (b.terminal_calm hd hs hil hl k X v a p.2 (A^2*Real.exp t))] with z hz hyz hf
  let D := b.earlierJet k X v a l z - b.earlierJet k X v a i z
  obtain ⟨f,hv',he⟩ := (hp z p.2).2
  have ht' : Real.sqrt (h.contact hl ht).S = Real.exp t := by
    change Real.sqrt (RealAxis.HeatSymbol.time (-t)) = _
    rw [RealAxis.HeatSymbol.time,neg_neg,Real.sqrt_sq (Real.exp_pos _).le]
  rw [ht'] at hv'
  have he₁ : D (f:H₀) = 0 := by
    unfold D earlierJet
    rw [ContinuousLinearMap.sub_apply,(hf hz.1 hz.2 f hv').2,sub_self]
  have hD : ‖D‖ ≤ ‖Y z‖ :=
    hyz.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have he₂ := D.le_opNorm (o.G z (normalPulse o p.2)-(f:H₀))
  rw [map_sub,he₁,sub_zero] at he₂
  unfold pulseChange
  have h₁ := (hp z p.1).1
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul h₁
    (he₂.trans (mul_le_mul hD he (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_)
  unfold o
  ring



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem chilled_norm {Q O : Contact Z₀ β} (hs : Alarm.Thermal.Slender (-Q.s))
    (hl : O.S ≤ Q.S) (hk : 0 < κ)
    (z : Z₀) (x : UnitTorus) (hf : LocalLeg (warm_pos O.positive)
      ((Q.a.L Q.s - O.a.L O.s) (Q.G z (normalPulse Q x))) x (Real.exp (-Q.s)) κ (C/O.S^2)) :
    ‖chilled Q O x z‖ ≤ (2*Reading.pulseCost+C)/O.S^2 := by
  have ha := Q.positive
  have hb := O.positive
  have hu : Q.S ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hs.1
  have hi : ‖((Q.base⁻¹:ℝ):ℂ)‖ ≤ 2/Q.S := by
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr Q.base_pos.le),
      le_div_iff₀ ha,inv_mul_le_iff₀ Q.base_pos,mul_comm Q.base]
    exact Reading.base_lower Q hu
  rw [chilled,add_div]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hf.bound (Real.exp_pos _) hs.1 hk.le))
  rw [normalPulse,norm_smul]
  refine (mul_le_mul hi (Reading.pulse_budget Q hu x) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) Reading.pulseCost_nn)
    (by positivity) (pow_le_pow_left₀ hb.le hl 2)

theorem EarlierSize.warm_approx (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hv : b.EarlierSize k X v a H c)
    (r : s.Shot y) (d : s.Shot t) (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hil : s.grid.firstFace y ≤ s.grid.firstFace t)
    (p : Ends) (a₀ : PulseLensCharges q) (hk : 0 < κ) (hC : 0 ≤ C)
    (hp : Alarm.Thermal.Slender t)
    (ht : (h.contact r.bound r.arc).S ≤ (h.contact d.bound d.arc).S)
    (hf : let Q := h.contact d.bound d.arc
          let O := h.contact r.bound r.arc
          ∀ z x, LocalLeg (warm_pos O.positive)
            ((Q.a.L Q.s - O.a.L O.s) (Q.G z (normalPulse Q x))) x (Real.exp (-Q.s)) κ (C/O.S^2))
    (hm : μ ≤ ν₀)
    (hU : ∀ᵐ z ∂μ, z ∈ h.safe (s.grid.firstFace t) ∧
      ∀ x ∈ ({p.1,p.2}:Set UnitTorus), Rest h (s.grid.firstFace y)
        (s.grid.firstFace t) x (A^2*Real.exp t) z) :
    let Q := h.contact d.bound d.arc
    let O := h.contact r.bound r.arc
    let L := 2*Reading.pulseCost+C
    Capped μ 128 (fun z => Reading.report Q.positive (b.earlierMark k X v a d z) p -
      Slab.passive Q O z (b.earlierMark k X v a r z) p)
      (liveError A c H (a₀.D+L) a₀.γ a₀.T a₀.ε O.S Q.S) := by
  intro Q O L
  let f := fun x z => returned Q O z (normalPulse Q x)
  have hL : 0 ≤ L := add_nonneg (mul_nonneg (by norm_num) Reading.pulseCost_nn) hC
  have hh (x : UnitTorus) (hx : x ∈ ({p.1,p.2}:Set UnitTorus)) :
      ∀ᵐ z ∂μ, ‖chilled Q O x z‖ ≤ (a₀.D+L)*A/O.S^2 ∧
        ‖f x z - chilled Q O x z‖ ≤ (a₀.D+L)*A/O.S^2*Real.exp (-(a₀.γ*A^2)) := by
    filter_upwards [hU] with z hz
    have hg : Alarm.Thermal.Slender (-Q.s) := by
      change Alarm.Thermal.Slender (-(-t))
      rwa [neg_neg]
    constructor
    · exact (chilled_norm hg ht hk z x (hf z x)).trans (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left a₀.hD).trans (le_mul_of_one_le_right (add_nonneg a₀.hD hL)
          (by linarith only [s.large]))) (sq_nonneg _))
    exact (a₀.patch h hil d.bound r.arc d.arc hp (hz.2 x hx) ht).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hL) s.pos.le) (sq_nonneg _)) (Real.exp_pos _).le)
  have hc := hv.cross r hr hβ a₀.hγ hm (F:=f p.1) (G:=f p.2)
    (F':=chilled Q O p.1) (G':=chilled Q O p.2) (hh p.1 (by simp)) (hh p.2 (by simp))
  have hg := hv.warm_change hd hs hil d.bound d.arc p (a₀.shell h d.bound d.arc hp) hm
    (hU.mono fun _ hz => ⟨hz.1,hz.2 p.2 (by simp)⟩)
  refine (hc.sub hg (by decide)).major ?_
  filter_upwards with z
  rw [b.warm_identity k X v a r d p z]
  have he : Slab.passive Q O z (b.earlierMark k X v a r z) p =
      ((Q.S^3:ℝ):ℂ)*b.earlierRead k X v a r (chilled Q O p.1) (chilled Q O p.2) z := by
    unfold Slab.passive earlierRead
    rw [Complex.ofReal_mul,mul_assoc]
  rw [he,←mul_sub,sub_right_comm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg Q.positive.le _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ Q.positive.le
    (h.observation_time d.bound d.arc))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

