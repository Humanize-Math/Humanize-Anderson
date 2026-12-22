import Critical.TangentThirdTrace


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextRoutingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
abbrev Channels (Ω : Type) := I → I → Slot Ω

/-- The measured covariance and the only three-point coefficients used
directly by its connected evolution. All quantities are in physical units. -/
def variance (V : Channels Ω) := d2 μ (V 0 0) (V 0 0)

def third (V : Channels Ω) (k : I) := d3 μ (V 0 0) (V 0 k) (V k 0)

/-- The terms besides the transported distinguished coefficient involve
only first and second connected moments. -/
def lowerOrders (V : Channels Ω) (k : I) :=
  let X := V 0 0
  let Y := V 0 k
  let Z := V k 0
  d2 μ X Y*avg μ Z.value + pair μ X.value Y.value*avg μ Z.tangent +
    d2 μ X Z*avg μ Y.value + pair μ X.value Z.value*avg μ Y.tangent

def varianceSource (V : Channels Ω) (k : I) :=
  2*source2 μ (V 0 0) (V 0 k) (V k 0)

/-- Inserting a connector in each of the three slots yields only
ordinary source terms of types 4, 3+1 and 2+2, each with a single
differentiated entry. No extra homogeneous three-point term is needed. -/
def ordinary (X Y Z W : Slot Ω) :=
  d4 μ X Y Z W +
    d3 μ X Y Z*avg μ W.value + triple μ X.value Y.value Z.value*avg μ W.tangent +
    d3 μ X Y W*avg μ Z.value + triple μ X.value Y.value W.value*avg μ Z.tangent +
    d2 μ X Z*pair μ Y.value W.value + pair μ X.value Z.value*d2 μ Y W +
    d2 μ X W*pair μ Y.value Z.value + pair μ X.value W.value*d2 μ Y Z

def thirdSource (V : Channels Ω) (k l : I) :=
  source3 μ (V 0 k) (V k 0) (V 0 l) (V l 0) +
  source3 μ (V 0 0) (V k 0) (V 0 l) (V l k) +
  source3 μ (V 0 0) (V 0 k) (V k l) (V l 0)

theorem variance_source (V : Channels Ω) (k : I) :
    varianceSource μ V k = 2*(third μ V k+lowerOrders μ V k) := by
  simp only [varianceSource,product2,lowerOrders,third]
  ring

theorem third_source (V : Channels Ω) (k l : I) :
    thirdSource μ V k l =
      ordinary μ (V 0 k) (V k 0) (V 0 l) (V l 0) +
      ordinary μ (V 0 0) (V k 0) (V 0 l) (V l k) +
      ordinary μ (V 0 0) (V 0 k) (V k l) (V l 0) := by
  simp only [thirdSource,ordinary,product3]

def connected (a : RealAxis.HeatSymbol) (x : ℝ) (V : Channels Ω) :=
  ∑' k, (multiplier a x k:ℂ)*varianceSource μ V k

def transport (a : RealAxis.HeatSymbol) (x : ℝ) (V : Channels Ω) (k : I) :=
  ∑' l, (multiplier a x l:ℂ)*thirdSource μ V k l

/-- A free term from a smaller time and any inhomogeneous increment
(including jumps) are both controlled by the three-slot price. -/
theorem carried {a : RealAxis.HeatSymbol} {V W : Channels Ω}
    (h : Price (radiusTime r) C (third μ V)) (hrt : r ≤ t)
    (hδ : Price (radiusTime t) M (third μ W-third μ V))
    {B : ℝ} (hb : Price (radiusTime t) B (lowerOrders μ W)) :
    ‖connected μ a t W‖ ≤ 256*Stay.traceMass*
      (radiusTime r/radiusTime t*charge (radiusTime r) (third μ V)+M+B) := by
  have hr : radiusTime r ≤ radiusTime t :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hrt) _
  have hx := (h.sharp.free hr).add hδ
  rw [add_sub_cancel] at hx
  have hw := (hx.add hb).scale 2
  have hu : (2:ℝ) • (third μ W + lowerOrders μ W) = varianceSource μ W := by
    funext k
    rw [variance_source,Pi.smul_apply,Complex.real_smul,Complex.ofReal_ofNat,Pi.add_apply]
  rw [hu,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hw
  obtain ⟨hm,hc⟩ := connector_trace a t
  exact (hw.connector _ hm).trans ((mul_le_mul_of_nonneg_right hc hw.nonnegative).trans_eq
    (by ring))

end Critical.Tangent.Cubic
