import Critical.TangentFlowProduct


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowTripleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {A B D : Ω → ℝ} {X Y Z : Random Ω} {U V : ℝ → Random Ω}
  {F G : I → Random Ω} {K L : ℝ}

variable {W : ℝ → Random Ω} {J : I → Random Ω}

theorem avg_add (hx : Integrable X μ) (hy : Integrable Y μ) :
    avg μ (X+Y) = avg μ X + avg μ Y := integral_add hx hy

theorem pair_add (hx : Guarded A X) (hy : Guarded B Y) (hz : Guarded B Z)
    (hb : Integrable B μ) (hab : Integrable (A*B) μ) :
    pair μ X (Y+Z) = pair μ X Y + pair μ X Z := by
  rw [pair,pair,pair,mul_add,avg_add ((hx.mul hy).integrable hab) ((hx.mul hz).integrable hab),
    avg_add (hy.integrable hb) (hz.integrable hb)]
  ring

theorem triple_add (hx : Guarded A X) (hy : Guarded B Y) (hz : Guarded D Z)
    {T : Random Ω} (ht : Guarded D T)
    (hd : Integrable D μ) (had : Integrable (A*D) μ) (hbd : Integrable (B*D) μ)
    (hp : Integrable (A*B*D) μ) :
    triple μ X Y (Z+T) = triple μ X Y Z+triple μ X Y T := by
  simp only [triple,mul_add,
    avg_add (((hx.mul hy).mul hz).integrable hp) (((hx.mul hy).mul ht).integrable hp),
    avg_add ((hx.mul hz).integrable had) ((hx.mul ht).integrable had),
    avg_add ((hy.mul hz).integrable hbd) ((hy.mul ht).integrable hbd),
    avg_add (hz.integrable hd) (ht.integrable hd)]
  ring

theorem Curve.triple_trace (h : Curve a t A U F) (k : Curve a t B V G)
    (j : Curve a t D W J) (ha : Integrable A μ) (hb : Integrable B μ)
    (hd : Integrable D μ) (hab : Integrable (A*B) μ)
    (had : Integrable (A*D) μ) (hbd : Integrable (B*D) μ) (hp : Integrable (A*B*D) μ) :
    Trace a t (fun s => triple μ (U s) (V s) (W s)) (fun l =>
      triple μ (F l) (V t) (W t) + triple μ (U t) (G l) (W t) +
        triple μ (U t) (V t) (J l)) := by
  have he (s : ℝ) : triple μ (U s) (V s) (W s) =
      pair μ (U s) (V s * W s) - pair μ (U s) (V s) * avg μ (W s) -
        pair μ (U s) (W s) * avg μ (V s) := by
    rw [pair_product];ring
  have hq : Integrable (A*(B*D)) μ := by rwa [← mul_assoc]
  simp_rw [he]
  refine (((h.pair_trace (k.product j) ha hbd hq).sub
    ((h.pair_trace k ha hb hab).mul (j.mean hd))).sub
      ((h.pair_trace j ha hd had).mul (k.mean hb))).congr ?_
  intro l
  rw [pair_add h.value ((k.piece l).mul j.value) (k.value.mul (j.piece l)) hbd hq,
    pair_product,pair_product,pair_product]
  ring

end Critical.Tangent.Cubic
