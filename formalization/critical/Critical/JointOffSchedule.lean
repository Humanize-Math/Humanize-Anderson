import Critical.JointOffCells

/-! Sum the centred increments along an increasing geometric mesh.
The two partial intervals at either end need not be geometric. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Filter ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 600000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

structure Schedule (μ : Measure Z) (L η C δ : ℝ) (k : ℕ) (X : Z → ℝ) where
  n : ℕ
  m : ℕ
  q₀ : ℝ
  pos : 0 < q₀
  le : q₀ ≤ η
  r : Fin n → ℝ
  order : ∀ i, r i = q₀*Real.exp (-δ*((Fin.rev i).val:ℝ))
  s : Fin m → ℝ
  endpoints : ∀ i, 0 < s i ∧ s i ≤ η
  count : (n:ℝ)+(m:ℝ) ≤ C*(1+Real.log L)
  extra : (m:ℝ) ≤ C
  mainLog : ∀ i, 1+|Real.log (r i)| ≤ C*(1+Real.log L)
  endLog : ∀ i, 1+|Real.log (s i)| ≤ C*(1+Real.log L)
  Y : Fin n → Z → ℝ
  E : Fin m → Z → ℝ
  total : ∀ z, X z = (∑j, Y j z) + (∑j, E j z)
  main : ∀ i, Colored μ L (r i) C k (Y i)
  extraCell : ∀ i, Colored μ L (s i) C k (E i)

def envelope (L η : ℝ) (k : ℕ) : ℝ :=
  (1+Real.log L)^(k+5)/Real.sqrt L + η^2*(1+|Real.log η|)^4

theorem envelope_limit {ι : Type*} {l : Filter ι} {L η : ι → ℝ}
    (hl : Tendsto L l atTop) (he : Tendsto η l (𝓝[>] (0:ℝ))) (k : ℕ) :
    Tendsto (fun n => envelope (L n) (η n) k) l (𝓝 0) :=
  tendsto_nonlinear_small_endpoint_envelope L η hl he (k+5)

namespace Schedule

def budget (A B C : ℝ) := A * (C^5 + (B+48*Real.exp 1*C))

private theorem total_threshold {η A B C L n m : ℝ} (k : ℕ) (ha : 0 < A) (hb : 0 ≤ B)
    (hc : 0 < C) (hl : 1 ≤ L) (hn : n + m ≤ C*(1+Real.log L)) (hm : m ≤ C) :
    A*((n+m)*(C*(1+Real.log L))^4*(1/Real.sqrt L)*(1+Real.log L)^k +
        (B+48*Real.exp 1*m)*η^2*(1+|Real.log η|)^4) ≤
      budget A B C * envelope L η k := by
  have hh := Real.log_nonneg hl
  have f := mul_le_mul_of_nonneg_right hn
    (by positivity : 0 ≤ (C*(1+Real.log L))^4*(1/Real.sqrt L)*(1+Real.log L)^k)
  have f' : (n+m)*(C*(1+Real.log L))^4*(1/Real.sqrt L)*(1+Real.log L)^k ≤
      C^5 * ((1+Real.log L)^(k+5)/Real.sqrt L) := by
    rw [pow_add]
    convert f using 1 <;> ring
  have g : (B+48*Real.exp 1*m)*η^2*(1+|Real.log η|)^4 ≤
      (B+48*Real.exp 1*C)*(η^2*(1+|Real.log η|)^4) := by
    rw [mul_assoc]
    gcongr
  unfold budget envelope
  rw [mul_assoc A]
  refine mul_le_mul_of_nonneg_left ((add_le_add f' g).trans ?_) ha.le
  rw [add_mul (C^5),mul_add (C^5),mul_add (B+48*Real.exp 1*C)]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

theorem rates (μ : Measure Z) [IsProbabilityMeasure μ] {C δ J : ℝ}
    (hc : 0 < C) (hd : 0 < δ) (hj : 0 ≤ J) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L : ℝ in atTop, ∀ {η : ℝ}, η ≤ 1 →
      ∀ {X : Z → ℝ}, Schedule μ L η C δ k X →
      μ.real {z | D * envelope L η k < |X z|} ≤ Real.exp (-((J+1)*L)) := by
  obtain ⟨B,hB,h⟩ :=
    exists_measure_fin_geometric_nonlinear_increments_with_endpoints_abs_gt_le hd k
  have hj' : 0 < J+2 := by positivity
  have ha := Colored.coeff_pos hc hj'
  refine ⟨budget (Colored.coeff C (J+2)) B C,by unfold budget; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), poly_budget (4*C) 1,
    Colored.bound (μ := μ) hc hj' k] with L hL hp hY
  intro η he X a
  have hl := Real.log_nonneg hL
  have hl₀ : 0 < L := zero_lt_one.trans_le hL
  have hl' : 1+Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hl₀]
  have hr (i : Fin a.n) : 0 < a.r i := by rw [a.order]; exact mul_pos a.pos (Real.exp_pos _)
  have h' := h (μ := μ) a.Y a.E a.s a.r a.pos a.le he zero_lt_one hL
    (by positivity : 0 ≤ C*(1+Real.log L)) ha.le
    (by positivity : 0 ≤ 4*Real.exp (-((J+2)*L))) a.order
    (fun i => by simpa only [Real.log_one,abs_zero,add_zero] using a.mainLog i)
    (fun i => ⟨(a.endpoints i).1,(a.endpoints i).2,by
      simpa only [Real.log_one,abs_zero,add_zero] using a.endLog i⟩)
    (fun i => hY (hr i) (a.mainLog i) (a.main i))
    (fun i => hY (a.endpoints i).1 (a.endLog i) (a.extraCell i))
  simp only [one_pow,mul_one,Fintype.card_fin,Real.log_one,abs_zero,add_zero] at h'
  refine (measureReal_mono ?_).trans (h'.trans ?_)
  · intro z hz
    exact lt_of_le_of_lt (total_threshold k ha hB hc hL a.count a.extra)
      (by rw [← a.total]; exact hz)
  · have hn := a.count.trans (mul_le_mul_of_nonneg_left hl' hc.le)
    rw [pow_one] at hp
    have hu : ((a.n:ℝ)+(a.m:ℝ))*4 ≤ Real.exp L := by linarith only [hn,hp]
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring

end Schedule
end Critical.Shield.Alarm.OffBall

