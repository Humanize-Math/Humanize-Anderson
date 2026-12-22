import Critical.TransitFilteredPay
import Critical.TransitFilteredCells

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredMomentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room
open Tangent.Even
open scoped ENNReal
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

theorem one_pair (l : ℕ) (hl : l < j₀) (i : Fin (s.grid.tiles l).n)
    (hc : q.setup.M * (allowance β A*markedAllowance β A v +
      sensorFactor m*markedAllowance β A v*(allowance β A*allowance β A)) ≤ source β A v)
    (hs : Sensor (y := y) h v V l (markedAllowance β A v))
    (hf : Forward p h l i) (hh : Paired p r h v V l i) :
    ∃ U : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ U z) ∧ AEStronglyMeasurable U ν ∧
      eLpNorm U 16 ν ≤ ENNReal.ofReal (source β A v/s.grid.t (l+1)*mass s l i) ∧
      ∀ᵐ z ∂ν, z ∈ h.alarmCell l i → combinedPrice p r h v V l i z ≤ U z := by
  obtain ⟨d,hD,hd,hq⟩ := sensor p h v V l hl hs i
  obtain ⟨f,hf⟩ := hf
  obtain ⟨g,k,hg⟩ := hh
  let t := region s l i
  have he := measurable_region s l i
  have ht := s.grid.pos (l+1)
  have he' := mass_nn s l i
  have hμ : (ν) univ ≤ 1 := (Measure.restrict_le_self _).trans (by simp)
  have hm := mul_nonneg (div_nonneg q.setup.nonneg ht.le) he'
  have hg' := ((g.response_bound t).add (k.response_bound t) (by decide)).mono
    (show markedAllowance β A v/2+markedAllowance β A v/2 ≤ markedAllowance β A v by linarith)
  have hu := (compound hμ hm (f.response_bound t) hg' hd).mono (allocation ht he' hc)
  refine ⟨_,?_,hu.measured,?_,?_⟩
  · intro z
    have hF := f.response_nn t z
    exact mul_nonneg hm (add_nonneg (mul_nonneg hF
      (add_nonneg (g.response_nn _ _) (k.response_nn _ _))) (mul_nonneg (hD z) (mul_nonneg hF hF)))
  · simpa only [Nat.cast_ofNat] using hu.upper
  filter_upwards [hg] with z hz
  intro hi
  refine paired_local (a₀) (b₀) z (region s l) (measurable_region s l) (blur s l)
    (h.mask l z) (h.maskRate l z v (V l z)) q.setup.nonneg ht _ _ _ i ?_
    (hD z) he' (f.response_nn t z) (hq z) (f.controls he (a₀).base_pos.le (hf z)) ?_
  · intro u _
    have hx : h.mask l z u ∈ Icc (0:ℝ) 1 :=
      m.range W s.grid h.symbol ⌊A⌋₊ l (h.stage l) (restore W z) u
    exact (abs_of_nonneg hx.1).trans_le hx.2
  obtain ⟨hr,hl⟩ := hz hi
  have hb := (b₀).base_pos
  have ht' := div_nonneg (a₀).base_pos.le (sq_nonneg (b₀).base)
  refine (mul_le_mul_of_nonneg_left (add_le_add (g.controls he ht' hr)
    (k.controls he ht' hl)) (sq_nonneg (b₀).base)).trans_eq ?_
  unfold mass
  field_simp
  ring

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
