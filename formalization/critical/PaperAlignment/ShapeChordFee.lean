import Critical.OriginMatrixMeter
import PaperAlignment.ShapeChordCompare
import PaperAlignment.ShapeChordClamp
import PaperAlignment.ShapeChordSample

/-! A random price with all fixed moments for a change of profile at
a fixed microscopic length. No exclusion event is used. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Critical.Shape
open scoped ENNReal
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) {l t : ℝ}


def inputFee (v : Input) (l : ℝ) (z : ℕ → Ω) :=
  ‖v.2.1.2.2‖ * (F.pinned r₀).reserve +
  (B/h.data.i.ε^2/(Real.pi/Real.sqrt (A+2))*|v.2.1.2.1| +
    h.data.g*(|l| * ‖ψ.sample (Seed.copy W 0) h.data.i.ε z -
      φ.sample (Seed.copy W 0) h.data.i.ε z‖) + |v.2.1.1|)

theorem inputFee_ge (v : Input) (l : ℝ) (z : ℕ → Ω) :
    ‖v.2.1.2.2‖ * (F.pinned r₀).reserve ≤ inputFee h v l z := by
  have hb := ((F.pinned r₀).start 0).hb
  have hg := h.data.g_positive
  unfold inputFee
  exact le_add_of_nonneg_right (by positivity)

theorem inputFee_nonneg (v : Input) (l : ℝ) (z : ℕ → Ω) :
    0 ≤ inputFee h v l z :=
  (mul_nonneg (norm_nonneg _) (Shot.reserve_nn (F.pinned r₀))).trans (inputFee_ge h v l z)

private theorem field_moment {n : ℕ} (hn : n ≠ 0) (χ : UnitTorusMollifier) :
    MemLp (χ.sample (Seed.copy W 0) h.data.i.ε) n ν₀ := by
  have hm := χ.measurable_sample (Seed.copy W 0) h.data.i.ε
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable (by exact_mod_cast hn)
    (by simp)).mp ?_
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  refine (χ.integrable_one_add_sample_norm_pow (Seed.copy W 0) h.data.i.positive n).mono'
    ((hm.norm.pow_const n).aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _

theorem inputFee_moment (v : Input) (l : ℝ) {n : ℕ} (hn : n ≠ 0) :
    MemLp (inputFee h v l) n ν₀ := by
  have hx := (field_moment h hn ψ).sub (field_moment h hn φ)
  exact (memLp_const (‖v.2.1.2.2‖ * (F.pinned r₀).reserve)).add
    (((memLp_const (B/h.data.i.ε^2/(Real.pi/Real.sqrt (A+2))*|v.2.1.2.1|)).add
    ((hx.norm.const_mul |l|).const_mul h.data.g)).add (memLp_const |v.2.1.1|))

theorem input_change (g : (F.pinned r₁).Room (w + t • v)) (hv : v.1 = 0)
    (hl : r₁.val = r₀.val + t*l) :
    ∀ᵐ z ∂ν₀, ‖g.source.V (restore W z) - h.source.V (restore W z)‖ ≤
      |t| * inputFee h v l z := by
  have hb := ((F.pinned r₀).start 0).hb
  have hn := F.pos
  have ha : 0 < Real.pi/Real.sqrt (A+2) := by positivity
  have he : g.data.i.ε = h.data.i.ε := by
    simp [Room.data,record_scale,hv]
  let V := Seed.copy W 0
  let χ (r : Shape) := segment φ ψ r.val r.property
  filter_upwards [sample_segment φ ψ h.data.i.positive r₀.property V,
    sample_segment φ ψ h.data.i.positive r₁.property V] with z h₀ h₁
  let X := ‖ψ.sample V h.data.i.ε z - φ.sample V h.data.i.ε z‖
  have hz : ∀ x, |((χ r₁).sample V g.data.i.ε z x).re -
        ((χ r₀).sample V h.data.i.ε z x).re| ≤ |t| * (|l| * X) := by
    intro x
    rw [he,← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans
      ((((χ r₁).sample V h.data.i.ε z - (χ r₀).sample V h.data.i.ε z).norm_coe_le_norm x).trans ?_)
    dsimp only [χ]
    rw [h₁,h₀,shapeNoise,shapeNoise,add_sub_add_left_eq_sub,← sub_smul,
      hl,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_mul,mul_assoc]
  have hx : 0 ≤ |t| * (|l| * X) := by unfold X; positivity
  have hm := VaryMatrix.initial_shape_motion W (χ r₁) (χ r₀)
    g.data.kinetic h.data.kinetic g.data.c h.data.c hb.le ha
    (i := g.data.i) (j := h.data.i) g.coupling_min h.coupling_min z hx hz
  have hg : coupling g.data.i.strength g.data.i.ε - coupling h.data.i.strength h.data.i.ε =
      t*v.2.1.2.1 := by
    change g.data.g - h.data.g = _
    rw [Room.data,Room.data,(values _ _ g.inside).2.1,(values _ _ h.inside).2.1]
    exact add_sub_cancel_left _ _
  have hc : g.data.c - h.data.c = t*v.2.1.1 := by
    rw [Room.data,Room.data,(values _ _ g.inside).1,(values _ _ h.inside).1]
    exact add_sub_cancel_left _ _
  have hnn := mul_nonneg (norm_nonneg v.2.1.2.2) (Shot.reserve_nn (F.pinned r₀))
  refine hm.trans ?_
  rw [hg,hc,abs_mul,abs_mul,he,sub_self,abs_zero,zero_add]
  unfold inputFee
  rw [mul_add |t| (‖v.2.1.2.2‖ * _)]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hnn))
  change _ + h.data.g * (|t| * (|l| * X)) + _ = _
  unfold X V
  ring

end ShapeGauges
end Critical.Shield.Method.Vary
end