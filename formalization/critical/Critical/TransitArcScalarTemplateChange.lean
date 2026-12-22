import Critical.TransitArcScalarProducts

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4



open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}


variable {b' v' h : ℝ} {k : I}

theorem mixed_change (hb : |b| ≤ 1) (hv : |v'| ≤ 1)
    (hu : |b-b'| ≤ h) (hw : |v-v'| ≤ h) : |b*v-b'*v'| ≤ 2*h := by
  rw [show b*v-b'*v' = b*(v-v')+(b-b')*v' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hh := (abs_nonneg _).trans hu
  exact (add_le_add (mul_le_mul hb hw (abs_nonneg _) zero_le_one)
    (mul_le_mul hu hv (abs_nonneg _) hh)).trans_eq (by ring)

theorem template_change (hs : 0 < s) (hL : ‖L‖ ≤ 1) (hb : |b| ≤ 1)
    (hb' : |b'| ≤ 1) (hv : |v'| ≤ 1) (hu : |b-b'| ≤ h) (hw : |v-v'| ≤ h) (k : I) :
    |template b s k - template b' s k| ≤ 256*h*weight s k ∧
    |templateMark b v s L k - templateMark b' v' s L k| ≤ 256*h*weight s k := by
  have hh := (abs_nonneg _).trans hu
  have he : |b^2-b'^2| ≤ 2*h := by rw [sq,sq];exact mixed_change hb hb' hu hu
  have hf := mixed_change hb hv hu hw
  have hg : 256*h*s ≤ 256*h*weight s k := mul_le_mul_of_nonneg_left (warm_small hs.le _) (by positivity)
  have hc := mul_le_mul he (kernel_bound hs k) (abs_nonneg _) (by positivity)
  have hi := mul_le_mul he (insertion_bound hs hL k) (abs_nonneg _) (by positivity)
  have hj := mul_le_mul (mul_le_mul_of_nonneg_left hf zero_le_two)
    (kernel_bound hs k) (abs_nonneg _) (by positivity)
  constructor
  · rw [template,template,← sub_mul,abs_mul]
    linarith only [hc,hg,mul_nonneg hh hs.le]
  rw [show templateMark b v s L k - templateMark b' v' s L k =
    2*(b*v-b'*v')*kernelSum s k + (b^2-b'^2)*insertedSum s L k by unfold templateMark;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  linarith only [hj,hi,hg,mul_nonneg hh hs.le]

theorem scaled_change {X X' : ℂ} {A A' D E : ℝ}
    (hs : 0 < σ) (hx : ‖X-X'‖ ≤ D*σ*E) (ha : |A-A'| ≤ 256*h*E) :
    ‖(X-(σ:ℂ)*A)-(X'-(σ:ℂ)*A')‖ ≤ (D+256*h)*σ*E := by
  rw [sub_sub_sub_comm,← mul_sub,← Complex.ofReal_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add hx (mul_le_mul_of_nonneg_left ha hs.le)).trans_eq (by ring)

end Critical.Tangent.Cubic.Feed.Scalar
