import FixedMass.NonlinearRelativeRemainderLimit
import FixedMass.PhysicalNonlinearScheduleGeometry

/-! Scale summation with the genuine geometric jumps and a bounded
number of nongeometric endpoint and microscopic corrections. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

theorem measureReal_abs_add_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (t u : ℝ) :
    μ.real {p | t+u < |X p+Y p|} ≤ μ.real {p | t < |X p|}+μ.real {p | u < |Y p|} := by
  have hSub : {p | t+u < |X p+Y p|} ⊆ {p | t < |X p|} ∪ {p | u < |Y p|} := by
    intro p hp
    by_contra hn
    have hx : |X p| ≤ t := le_of_not_gt fun h ↦ hn (Or.inl h)
    have hy : |Y p| ≤ u := le_of_not_gt fun h ↦ hn (Or.inr h)
    exact (not_lt_of_ge ((abs_add_le (X p) (Y p)).trans (add_le_add hx hy))) hp
  exact (measureReal_mono hSub).trans (measureReal_union_le _ _)

theorem nonlinear_endpoint_logWeight_le {q η z : ℝ} (hq : 0 < q) (hqη : q ≤ η) (hη : η ≤ 1) :
    q^2*(1+|Real.log q|+|Real.log z|)^4 ≤
      ((Nat.factorial 4:ℕ):ℝ)*Real.exp 1*η^2*(1+|Real.log η|+|Real.log z|)^4 := by
  have hη₀ : 0 < η := hq.trans_le hqη
  let v := Real.log η-Real.log q
  have hv : 0 ≤ v := sub_nonneg.mpr (Real.log_le_log hq hqη)
  have hηLog := Real.log_nonpos hη₀.le hη
  have hqLog := Real.log_nonpos hq.le (hqη.trans hη)
  let U := 1+|Real.log η|+|Real.log z|
  have hU₁ : 1 ≤ U :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hU : 0 ≤ U := zero_le_one.trans hU₁
  have hlog : 1+|Real.log q|+|Real.log z| = U+v := by
    dsimp only [U,v]
    rw [abs_of_nonpos hqLog,abs_of_nonpos hηLog]
    ring
  have hvExp : q = η*Real.exp (-v) := by
    rw [show -v = Real.log q-Real.log η by dsimp only [v]; ring,
      Real.exp_sub,Real.exp_log hq,Real.exp_log hη₀]
    field_simp [hη₀.ne']
  have hV : (1+v)^4 ≤ (Nat.factorial 4:ℝ)*Real.exp (1+v) := by
    have h := (div_le_iff₀ (by positivity : 0 < (Nat.factorial 4:ℝ))).1
      (Real.pow_div_factorial_le_exp (1+v) (by positivity) 4)
    exact h.trans_eq (mul_comm _ _)
  have hPow : (U+v)^4 ≤ (U*(1+v))^4 := by
    apply pow_le_pow_left₀ (add_nonneg hU hv)
    have h := le_mul_of_one_le_left hv hU₁
    nlinarith only [h]
  have hTiny : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr hv)
  rw [hlog]
  calc
    _ ≤ q^2*(U*(1+v))^4 := mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
    _ = (η^2*U^4)*(Real.exp (-(2*v))*(1+v)^4) := by
      nth_rw 1 [hvExp]
      rw [mul_pow,mul_pow,← Real.exp_nat_mul]
      push_cast
      rw [show (2:ℝ)*(-v) = -(2*v) by ring]
      ring
    _ ≤ (η^2*U^4)*(Real.exp (-(2*v))*((Nat.factorial 4:ℝ)*Real.exp (1+v))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (Real.exp_nonneg _)) (by positivity)
    _ = (η^2*U^4)*((Nat.factorial 4:ℝ)*Real.exp 1*Real.exp (-v)) := by
      rw [Real.exp_add]
      have h := Real.exp_add (-(2*v)) v
      rw [show -(2*v)+v = -v by ring] at h
      rw [h]
      ring
    _ ≤ (η^2*U^4)*((Nat.factorial 4:ℝ)*Real.exp 1) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hTiny) (by positivity)
    _ = _ := by dsimp only [U]; ring

set_option maxHeartbeats 1300000 in
theorem exists_measure_geometric_nonlinear_increments_with_endpoints_abs_gt_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (s : Finset ℕ) (X : ℕ → Ω → ℝ) (E : I → Ω → ℝ) (qE : I → ℝ) {η a₀ z L U C v : ℝ},
      0 < a₀ → a₀ ≤ η → η ≤ 1 → 0 < z → 1 ≤ L → 0 ≤ U → 0 ≤ C → 0 ≤ v →
      let q (j : ℕ) := a₀*Real.exp (-δ*(j:ℝ))
      let u (q : ℝ) := 1+|Real.log q|+|Real.log z|
      let T (q : ℝ) := C*(u q^4*((z/Real.sqrt L)*(1+Real.log L)^k+z^2*q^2)+z^2*q^3)
      (∀ j ∈ s, u (q j) ≤ U) →
      (∀ i, 0 < qE i ∧ qE i ≤ η ∧ u (qE i) ≤ U) →
      (∀ j ∈ s, μ.real {p | T (q j) < |X j p|} ≤ v) →
      (∀ i, μ.real {p | T (qE i) < |E i p|} ≤ v) →
      μ.real {p | C*(((s.card:ℝ)+(Fintype.card I:ℝ))*U^4*(z/Real.sqrt L)*(1+Real.log L)^k +
        (B+48*Real.exp 1*(Fintype.card I:ℝ))*z^2*η^2*(u η)^4)
        < |(∑ j ∈ s, X j p)+(∑ i, E i p)|} ≤ ((s.card:ℝ)+(Fintype.card I:ℝ))*v := by
  obtain ⟨B,hB,hGeo⟩ := exists_nonlinear_geometric_scale_log_sum_le hδ 4
  refine ⟨48*Real.exp 1*B,by positivity,?_⟩
  intro Ω I _ _ μ _ s X E qE η a₀ z L U C v ha₀ haη hη₁ hz hL hU hC hv q u T hU' hE hX hETail
  let a := (z/Real.sqrt L)*(1+Real.log L)^k
  let b := z^2
  have hLog : 0 ≤ 1+Real.log L := add_nonneg zero_le_one (Real.log_nonneg hL)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := sq_nonneg _
  have hTerm {q₁ : ℝ} (hq : 0 ≤ q₁) (hq₁ : q₁ ≤ 1) (hqU : u q₁ ≤ U) :
      T q₁ ≤ C*(U^4*a+2*b*(q₁^2*(u q₁)^4)) := by
    have hu : 1 ≤ u q₁ :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
    have hL₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hu) hqU 4) ha
    have hL₂ : q₁^3 ≤ q₁^2*(u q₁)^4 := by
      rw [show (3:ℕ) = 2+1 by norm_num,pow_add,pow_one]
      exact (mul_le_of_le_one_right (sq_nonneg _) hq₁).trans
        (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hu))
    have hL₃ := mul_le_mul_of_nonneg_left hL₂ hb
    change C*((u q₁)^4*(a+b*q₁^2)+b*q₁^3) ≤ _
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hL₁,hL₃]) hC
  have hG₁ (j : ℕ) : q j ≤ 1 :=
    (mul_le_of_le_one_right ha₀.le (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg _)))).trans (haη.trans hη₁)
  have hG₀ (j : ℕ) : 0 ≤ q j := mul_nonneg ha₀.le (Real.exp_nonneg _)
  have hSumG : (∑ j ∈ s, T (q j)) ≤ C*((s.card:ℝ)*U^4*a+48*Real.exp 1*B*b*η^2*(u η)^4) := by
    refine (Finset.sum_le_sum (fun j hj ↦ hTerm (hG₀ j) (hG₁ j) (hU' j hj))).trans ?_
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have hAnchor := nonlinear_endpoint_logWeight_le (z := z) ha₀ haη hη₁
    have hScales : (∑ j ∈ s, (q j)^2*(u (q j))^4) ≤
        B*((Nat.factorial 4:ℝ)*Real.exp 1*η^2*(u η)^4) := by
      calc
        _ ≤ B*a₀^2*(u a₀)^4 := hGeo ha₀ (haη.trans hη₁) hz s
        _ = B*(a₀^2*(u a₀)^4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hAnchor hB
    refine mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hScales (show 0 ≤ 2*b by positivity)) _) hC |>.trans_eq ?_
    norm_num [Nat.factorial] <;> ring_nf <;> simp
  have hSumE : (∑ i, T (qE i)) ≤ C*((Fintype.card I:ℝ)*U^4*a+
      48*Real.exp 1*(Fintype.card I:ℝ)*b*η^2*(u η)^4) := by
    have hOne (i : I) : T (qE i) ≤ C*(U^4*a+48*Real.exp 1*b*η^2*(u η)^4) := by
      obtain ⟨h0,h1,hU⟩ := hE i
      refine (hTerm h0.le (h1.trans hη₁) hU).trans ?_
      have h := nonlinear_endpoint_logWeight_le (z := z) h0 h1 hη₁
      apply mul_le_mul_of_nonneg_left _ hC
      refine add_le_add_left ((mul_le_mul_of_nonneg_left h (show 0 ≤ 2*b by positivity)).trans_eq ?_) _
      norm_num [Nat.factorial]
      ring
    exact (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hOne i)).trans_eq (by simp; ring)
  have hGS := measureReal_finset_sum_abs_gt_le s X (fun j ↦ T (q j)) v hX
  have hES := measureReal_finset_sum_abs_gt_le Finset.univ E (fun i ↦ T (qE i)) v (fun i _ ↦ hETail i)
  have hLim : (∑ j ∈ s, T (q j))+(∑ i, T (qE i)) ≤ C*(((s.card:ℝ)+(Fintype.card I:ℝ))*U^4*a+
      (48*Real.exp 1*B+48*Real.exp 1*(Fintype.card I:ℝ))*b*η^2*(u η)^4) :=
    (add_le_add hSumG hSumE).trans_eq (by ring)
  have hLim' : (∑ j ∈ s, T (q j))+(∑ i, T (qE i)) ≤
      C*(((s.card:ℝ)+(Fintype.card I:ℝ))*U^4*(z/Real.sqrt L)*(1+Real.log L)^k+
        (48*Real.exp 1*B+48*Real.exp 1*(Fintype.card I:ℝ))*z^2*η^2*(u η)^4) :=
    hLim.trans_eq (by dsimp only [a,b]; ring)
  exact (measureReal_mono (fun _ hp ↦ hLim'.trans_lt hp)).trans
    ((measureReal_abs_add_gt_le (fun p ↦ ∑ j ∈ s, X j p) (fun p ↦ ∑ i, E i p) _ _).trans
      ((add_le_add hGS hES).trans_eq (by rw [Finset.card_univ,← add_mul])))

end FixedMass
