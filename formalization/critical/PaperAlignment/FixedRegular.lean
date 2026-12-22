import PaperAlignment.FixedPair

/-! Local Lipschitz estimates for arbitrary fixed measurements. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

private theorem scalar_frozen {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {X Y : Z → ℝ} {a L : ℝ} (ha : 0 ≤ a)
    (hx : Measurable X) (hy : Measurable Y) (hL : 0 ≤ L)
    (hb : ∀ z, |X z| ≤ L) (hc : ∀ z, |Y z| ≤ L)
    (hi : (∫ z, (X z - Y z)^2 ∂μ) ≤ a^2) :
    |(∫ z, X z ∂μ) - (∫ z, Y z ∂μ)| ≤ a ∧
    |variance X μ - variance Y μ| ≤ 4*L*a := by
  have hX : MemLp X 2 μ := MemLp.of_bound hx.aestronglyMeasurable L
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hY : MemLp Y 2 μ := MemLp.of_bound hy.aestronglyMeasurable L
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hc z)
  have hx' := hX.integrable (by norm_num)
  have hy' := hY.integrable (by norm_num)
  have hΔ : (∫ z, |X z - Y z| ∂μ) ≤ a := by
    have hh := variance_nonneg (fun z => |X z-Y z|) μ
    rw [variance_def' (show MemLp (fun z => |X z-Y z|) 2 μ from (hX.sub hY).abs)] at hh
    simp only [Pi.pow_apply,sq_abs] at hh
    exact (sq_le_sq₀ (integral_nonneg (fun _ => abs_nonneg _)) ha).mp
      ((sub_nonneg.mp hh).trans hi)
  have hr : |(∫ z, X z ∂μ) - (∫ z, Y z ∂μ)| ≤ a := by
    rw [← integral_sub hx' hy',← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans hΔ
  have hs : |(∫ z, (X z)^2 ∂μ) - (∫ z, (Y z)^2 ∂μ)| ≤ 2*L*a := by
    rw [← integral_sub hX.integrable_sq hY.integrable_sq,← Real.norm_eq_abs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hΔ (by positivity : 0 ≤ 2*L))
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hx'.sub hy').abs.const_mul _) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans
      ((add_le_add (hb z) (hc z)).trans_eq (two_mul _).symm)) (abs_nonneg _)
  have h₁ : |∫ z, X z ∂μ| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (by simpa only [Real.norm_eq_abs] using
      (Filter.Eventually.of_forall hb : ∀ᵐ z ∂μ, |X z| ≤ L)) |>.trans_eq (by simp)
  have h₂ : |∫ z, Y z ∂μ| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (by simpa only [Real.norm_eq_abs] using
      (Filter.Eventually.of_forall hc : ∀ᵐ z ∂μ, |Y z| ≤ L)) |>.trans_eq (by simp)
  refine ⟨hr,?_⟩
  rw [variance_def' hX,variance_def' hY,sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add hs ?_).trans_eq
    (show 2*L*a + 2*L*a = 4*L*a by ring))
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le ..).trans
    ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)) hr (abs_nonneg _) (by positivity)


theorem atMatrix_regular (b : State) (k : Grid 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input}, g.Room w → g.Room u → Allows β w b → Allows β u b →
      |(∫ z, p.atMatrix b k w z ∂ν₀) - (∫ z, p.atMatrix b k u z ∂ν₀)| ≤ C * dist w u ∧
      |variance (p.atMatrix b k w) ν₀ - variance (p.atMatrix b k u) ν₀| ≤ C * dist w u := by
  obtain ⟨K,hK,hs⟩ := p.matrix_majorant
  let a := (refSum t₀ (kinetic b) k)^2
  let M := a * (2*(t₀/β)) + |refSum t₀ (kinetic b) k|
  have ht := Mass.pos y
  have hp := q.beta
  have hM : 0 ≤ M := by unfold M a; positivity
  have ha : 0 ≤ a := sq_nonneg _
  let L := a*Real.sqrt K
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨max L (4*M*L),by positivity,?_⟩
  intro w u hw hu hb hb'
  obtain ⟨D,hD,hd,hv⟩ := hs hw hu
  have hX := (p.atMatrix_lp hw hb k).sub (p.atMatrix_lp hu hb' k)
  have hc : (∫ z, (p.atMatrix b k w z - p.atMatrix b k u z)^2 ∂ν₀) ≤ (L*dist w u)^2 := by
    unfold L
    rw [mul_pow,mul_pow,Real.sq_sqrt hK,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
    rw [←integral_const_mul]
    refine integral_mono hX.integrable_sq (hD.const_mul _) (fun z => ?_)
    change (p.atMatrix b k w z - p.atMatrix b k u z)^2 ≤ a^2*D z^2
    rw [←mul_pow,←sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simp only [p.atMatrix_eq hw,p.atMatrix_eq hu,ordinary,Meter.diagonal,
      sub_sub_sub_cancel_right,←mul_sub,←entry_sub,abs_mul,abs_of_nonneg
      (sq_nonneg (refSum t₀ (kinetic b) k))]
    exact mul_le_mul_of_nonneg_left
      ((entry_le _ ((torusOperatorMode_orthonormal 1).norm_eq_one _) _).trans (hv b hb hb' z))
      ha
  have hh := scalar_frozen (μ:=ν₀) (show 0 ≤ L * dist w u by positivity)
    (p.atMatrix_meas hw hb k) (p.atMatrix_meas hu hb' k) hM
    (p.atMatrix_bound hw hb k) (p.atMatrix_bound hu hb' k) hc
  exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg),
    (hh.2.trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)⟩

end Shot
end Gauge
end Critical.Shield.Method.Vary
