import Critical.AlarmFluxMixedSeries
import Critical.AlarmFluxConstantBound

/-! The two moving and two fixed contractions contribute six loop
factors. The mean removes four, leaving two in the marked clock. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem mixed_cancel {T a b j I D e f G H L E R : ℝ}
    (ht : |T - b*j*(2*e + 2*f)| ≤ 32*G)
    (hj : |j| ≤ H) (ha : |a + 2*I*b| ≤ L)
    (he : |b| * (8*|e-I|+4*|f-2*I|) ≤ E)
    (hr : |2*I*b-1/(4*D)| ≤ R) :
    |T + 2*a*j - j/(4*D)| ≤ 32*G + (E + 2*L + R)*H := by
  have hp : |2*e+2*f-6*I| ≤ 8*|e-I|+4*|f-2*I| := by
    rw [show 2*e+2*f-6*I = 2*(e-I) + 2*(f-2*I) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_nonneg (e-I),abs_nonneg (f-2*I)]
  have he' : |b*(2*e+2*f-6*I)| ≤ E := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans he
  have hl : |2*(a+2*I*b)| ≤ 2*L := by
    rw [abs_mul,abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left ha zero_le_two
  have hh : |b*(2*e+2*f-6*I)+2*(a+2*I*b)+(2*I*b-1/(4*D))| ≤ E+2*L+R :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add he' hl)) hr)
  rw [show T + 2*a*j - j/(4*D) =
    (T - b*j*(2*e+2*f)) + (b*(2*e+2*f-6*I)+2*(a+2*I*b)+(2*I*b-1/(4*D)))*j by ring]
  refine (abs_add_le _ _).trans (add_le_add ht ?_)
  rw [abs_mul]
  exact mul_le_mul hh hj (abs_nonneg _) ((abs_nonneg _).trans hh)

theorem sym_fields (r : Scan.Track v) (ho : v.p.Origin W φ L B)
    (hj : j ≤ r.k) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    SymField (r.field j x) ∧ SymField (J r j x) := by
  obtain ⟨A,hA,hv⟩ := r.bounded ho hj
  obtain ⟨D,hD,hu⟩ := Mark.bounded r ho hj
  exact ⟨⟨r.measurable_field ho.regular hj hx _,⟨A,hA,fun z => (hv _ hx z).1⟩,
    r.field_symm ho hj hx⟩,⟨J_meas r ho hj hx _,⟨D,hD,fun z => (hu _ hx z).1⟩,
    fun z => Flux.symmetric ho (hj.trans r.prior) hx z true⟩⟩

def mixedError (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x b : ℝ) :=
  crossResidual (supply P) ((full v).field j x) (J (full v) j x) v.p.a x
    (b * meanJ (full v) j x)

theorem drift_bound (ho : v.p.Origin W φ L B)
    (hj : j ≤ v.j) (hx : x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)))
    (ht : (radiusTime x/4)^2 * scalarTrace (radiusTime x/4) ≤ 1) {b I E G H R : ℝ}
    (hm : volumeCost (mixedError v j x b) ≤ radiusTime x * G)
    (ha : |Mass.factor v.p.a x * (∫ z, Kernel.constant ((full v).field j x) z ∂supply P)
      + 2*I*b| ≤ H)
    (he : |b| * (8*|Mass.edge v.p.a x-I|+4*|Mass.edge₀ v.p.a x-2*I|) ≤ E)
    (hr : |2*I*b-1/(4*remaining v x)| ≤ R) :
    |driftError v j x| ≤ 32*G + (E + 2*H + R)*(2/(10*q.setup.δ))^2 := by
  let r := full v
  obtain ⟨h,g⟩ := sym_fields r ho hj hx
  have hu := cross_price (supply P) h g v.p.a x (b * meanJ r j x) ht
  have hh := crossedMass_eq (supply P) h g v.p.a x
  change driftJ r j x = crossedMass (supply P) (r.field j x) (J r j x) v.p.a x +
    2 * Mass.factor v.p.a x * (∫ z, Kernel.constant (r.field j x) z ∂supply P) *
    meanJ r j x at hh
  rw [driftError,hh,mul_assoc (2:ℝ) (Mass.factor v.p.a x)]
  apply mixed_cancel _ (constant_bound r ho hj hx) ha he hr
  refine hu.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 32)) (pos x).le).trans_eq ?_)
  rw [mul_left_comm,mul_div_cancel_left₀ _ (pos x).ne']

end Critical.Shield.Alarm.OffBall.Source.Mark

