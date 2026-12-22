import PaperAlignment.RealFiniteClosed

/-! The quantitative, unsigned estimate in Appendix F.5. We keep the
two time integrals separate until each has been proved integrable. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open MeasureTheory Set PAM4D FixedMass
set_option maxHeartbeats 850000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {Q : Entries}

theorem log_cost_physical (hQ : Q ∈ interior) :
    (∫ x, ((pair m).φ x + (pair (pair m)).φ x) * |Real.log (dualRadius Q x)|) ≤
      |2 * Real.log 2 - eulerConstant| + 1 / lead Q *
        ((∫ t in Ioc 0 1, traceAt (lo m) Q t) + ∫ t in Ioi 1, traceAt (hi m) Q t) := by
  let c := 2 * Real.log 2 - eulerConstant
  let A (x : X) := ∫ t in Ioc 0 1, hot m Q t x
  let D (x : X) := ∫ t in Ioi 1, cold m Q t x
  have ha : Integrable A := (hot_total m hQ).integral_prod_right
  have hd : Integrable D := (cold_total m hQ).integral_prod_right
  have hn (x : X) : 0 ≤ A x := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hot_bounds m Q ht.1 x).1
  have hp (x : X) : 0 ≤ D x := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact sub_nonneg.mpr (hot_bounds m Q (zero_lt_one.trans ht) x).2
  have eA : (∫ t in Ioc 0 1, traceAt (lo m) Q t) = lead Q * ∫ x, A x := by
    have e : (∫ t in Ioc 0 1, traceAt (lo m) Q t) =
        ∫ t in Ioc 0 1, lead Q * ∫ x, hot m Q t x :=
      setIntegral_congr_fun measurableSet_Ioc fun _ ht => hot_trace m hQ ht.1
    rw [e, integral_const_mul, integral_integral_swap (hot_total m hQ)]
  have eD : (∫ t in Ioi 1, traceAt (hi m) Q t) = lead Q * ∫ x, D x := by
    have e : (∫ t in Ioi 1, traceAt (hi m) Q t) =
        ∫ t in Ioi 1, lead Q * ∫ x, cold m Q t x :=
      setIntegral_congr_fun measurableSet_Ioi fun _ ht => cold_trace m hQ (zero_lt_one.trans ht)
    rw [e, integral_const_mul, integral_integral_swap (cold_total m hQ)]
  have pe : ∀ x, ((pair m).φ x + (pair (pair m)).φ x) * |Real.log (dualRadius Q x)| =
      |physicalLog m Q x| := by
    intro x
    rw [physicalLog,abs_mul,abs_of_nonneg (add_nonneg ((pair m).nonneg x)
      ((pair (pair m)).nonneg x))]
  simp_rw [pe]
  rw [eA,eD,← mul_add,one_div,inv_mul_cancel_left₀ (scalar_lead hQ).ne']
  have hu : Integrable (fun x => (blend m).φ x * |c| + (A x + D x)) :=
    ((density_int (blend m)).mul_const |c|).add (ha.add hd)
  calc
    _ ≤ ∫ x, (blend m).φ x * |c| + (A x + D x) := by
      refine integral_mono_ae (physicalLog_integrable m hQ).abs hu ?_
      filter_upwards [ne_zero_ae] with x hx
      have hh : A x - D x = (blend m).φ x * c - physicalLog m Q x := balance_value m hQ hx
      have he : physicalLog m Q x = (blend m).φ x * c - (A x - D x) := by linarith
      calc
        _ = |(blend m).φ x * c - (A x - D x)| := congrArg abs he
        _ ≤ |(blend m).φ x * c| + (|A x| + |D x|) :=
          (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
        _ = _ := by rw [abs_mul,abs_of_nonneg ((blend m).nonneg x),
          abs_of_nonneg (hn x),abs_of_nonneg (hp x)]
    _ = _ := by
      erw [integral_add ((density_int (blend m)).mul_const |c|) (ha.add hd),
          integral_add ha hd,integral_mul_const,(blend m).mass,one_mul]

end Critical.TwoLoop.Return.FinitePart
