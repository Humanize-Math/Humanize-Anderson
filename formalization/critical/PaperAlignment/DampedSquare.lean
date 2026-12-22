import PaperAlignment.DampedRegular
import Critical.TransitFreezeRegular
import Critical.TransitFreezePrice
import Critical.TransitTangentLarge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarSquareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
namespace Shot
variable {X Y : ℝ} (p : s.Large X Z) (b : s.Shot (-Critical.Budget.a*Z))
  (h : s.Room w) (g : s.Room u) {σ : ℝ} {f : UnitTorusL2}
  (hs : 0 < σ) (hdamp : (σ⁻¹)^2 ≤ X) (hf : ‖f‖^2 ≤ X)

include p hs hdamp hf
local notation "F" => b.detector σ f

theorem detector_cost (z : ℕ → Ω) :
    |F w z-F u z| ≤ (X^16 * Real.exp (historyExponent m*A)) * charge X h g z := by
  let T := Real.exp (historyExponent m*A) * charge X h g z
  have hc := covers_dist p.account h g z
  have he : charge X h g z ≤ T := le_mul_of_one_le_left (dist_nonneg.trans hc)
    (Real.one_le_exp_iff.mpr (mul_nonneg (historyExponent_nonneg m) s.pos.le))
  have h₀ := (dist_nonneg.trans hc).trans he
  let j := s.grid.firstFace (-Critical.Budget.a*Z)
  have h₁ : ∀ i k, |h.data.G i k - g.data.G i k| ≤ T :=
    fun i k => (h.matrix_dist g i k).trans (hc.trans he)
  have h₂ : ‖(h.stage j).V (restore W z) - (g.stage j).V (restore W z)‖ ≤ T :=
    history_exp h g z b.bound (covers_matrix p.account h g z) (covers_field p.account h g z)
  have hx : 1 / (h.contact b.bound b.arc).S ≤ X := by
    change 1 / RealAxis.HeatSymbol.time (-(-Critical.Budget.a*Z)) ≤ X
    rw [RealAxis.HeatSymbol.time,p.account.ambient,one_div,← Real.exp_nat_mul,← Real.exp_neg,
      Real.exp_le_exp]
    push_cast
    have hh := p.charges.pos
    have ha := p.charges.low
    unfold Critical.Budget.a
    linarith
  have hd := Lens.Pin.seen_lip h.cube g.cube h₀ h₁ (h.contact b.bound b.arc)
    (g.contact b.bound b.arc) z rfl rfl rfl p.screen
    hx ((g.bounded b.bound _).trans p.spread)
    h₂ p.big (σ := σ) hs hdamp h.near g.near q.short
  rw [b.detector_eq _ _ h,b.detector_eq _ _ g,← Real.dist_eq]
  refine (Lens.Scalar.test_lip f (Lens.Scalar.upper f (h.seen b.bound b.arc) z hs)
    (Lens.Scalar.upper f (g.seen b.bound b.arc) z hs)).trans ?_
  rw [dist_eq_norm]
  exact (mul_le_mul hf hd (norm_nonneg _) p.account.pos.le).trans_eq (by unfold T; ring)

theorem detector_square (hr : 0 < R) (hr' : R ≤ 1) (hu : RollingNoise.Box.Fits R h.indexScale)
    (hv : RollingNoise.Box.Fits R g.indexScale) :
    Integrable (fun z => (F w z-F u z)^2) ν₀ ∧
      (∫ z, (F w z-F u z)^2 ∂ν₀) ≤
        X^46 * Real.exp (historyExponent m*A)^2 * dist w u^2 := by
  obtain ⟨hi,hd⟩ := charge_second p.account h g hr hr' hu hv
  let L := X^16 * Real.exp (historyExponent m*A)
  have hb (z : ℕ → Ω) : (F w z-F u z)^2 ≤ L^2*charge X h g z^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (detector_cost p b h g hs hdamp hf z) _
  have hx : Integrable (fun z => (F w z-F u z)^2) ν₀ := by
    refine (hi.const_mul (L^2)).mono' ?_ (.of_forall fun z => ?_)
    · exact (((b.detector_integrable f hs w).aemeasurable.sub
        (b.detector_integrable f hs u).aemeasurable).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb z
  refine ⟨hx,(integral_mono hx (hi.const_mul (L^2)) hb).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq (by unfold L; ring)

theorem detector_secants (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hY : crudePrice m ≤ Y) : SquareSecants ν₀ F w v (Real.exp (Y*A)) := by
  obtain ⟨R,hr,hr',he⟩ := scale_window hw.self_of_nhds
  refine ⟨b.detector_integrable f hs,?_⟩
  filter_upwards [offsets_base.eventually (hw.and he),(offsets_move v).eventually (hw.and he),
    self_mem_nhdsWithin] with a ha hb hh
  obtain ⟨hi,hd⟩ := detector_square p b hb.1 ha.1 hs hdamp hf hr hr' (hb.2 hb.1) (ha.2 ha.1)
  have ht : a.2 ≠ 0 := hh
  dsimp only [Tangent.change]
  simp only [div_pow]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_div_assoc]
  have hc : a.2^2 * ‖v‖^2 / a.2^2 = ‖v‖^2 := mul_div_cancel_left₀ _ (pow_ne_zero _ ht)
  rw [hc,p.account.ambient]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have ht' : 108+2*historyExponent m ≤ Y := (le_max_right _ _).trans hY
  linarith only [mul_le_mul_of_nonneg_right ht' s.pos.le]

end Shot
end Gauge
end Critical.Shield.Method.Vary
