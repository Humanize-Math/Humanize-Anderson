import Critical.TransitHeatSingle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatArcPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot

private theorem inner_envelope {t a F δ G U Z p P H T L E Y : ℝ} (ht : 0 < t)
    (hf : 0 ≤ F) (hr : 0 ≤ δ) (hg : 0 ≤ G) (hu : 0 ≤ U) (hz : 0 ≤ Z)
    (hh : 0 ≤ H) (hT : 0 ≤ T) (hl : 8 ≤ L) (hE : 0 ≤ E) (he : E ≤ 1)
    (hc : F ≤ L) (ha : a^2 ≤ t^2) (hp : t*p ≤ P) (hY : Y ≤ 2*Z) (hδ : δ ≤ E) :
    (a^2*(H*(L^3)^2 + T*(E*(2*L^3+E))) +
      t*F*(Y*(t*δ) + p*(G*U)*(t*F+t*δ)))/t ≤
    t*(L^7*(H+E*(T+Z))) + F*(F+δ)*P*G*U := by
  have hx : 1 ≤ L := by linarith only [hl]
  have hL : 0 ≤ L := zero_le_one.trans hx
  have he₁ : (L^3)^2 ≤ L^7 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by decide)
  have he₂ : 2*L^3 + E ≤ L^7 := by
    have hu := pow_le_pow_right₀ hx (by decide : 4 ≤ 7)
    have hv := one_le_pow₀ (n := 3) hx
    linarith only [hu,hv,he,mul_le_mul_of_nonneg_right hl (pow_nonneg hL 3)]
  have he₃ : 2*F ≤ L^7 := by
    have hu := pow_le_pow_right₀ hx (by decide : 2 ≤ 7)
    linarith only [hu,hc,hL,mul_le_mul_of_nonneg_right hl hL]
  have h₁ : a^2*(H*(L^3)^2 + T*(E*(2*L^3+E))) ≤ t^2*(H*L^7+T*(E*L^7)) := by gcongr
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hY hδ hr (by positivity))
    (show 0 ≤ t^2*F by positivity)
  have h₃ := mul_le_mul_of_nonneg_right he₃ (show 0 ≤ t^2*Z*E by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hp (show 0 ≤ t*F*(F+δ)*G*U by positivity)
  rw [div_le_iff₀ ht]
  linarith only [h₁,h₂,h₃,h₄]

theorem arc_price {i d : ℕ} (hj : j < s.grid.k)
    (ht : s.grid.t (j+1) ≤ A^d*s.grid.t (i+1)) :
    s.grid.t (j+1)*Shot.price s i j ≤ actionPrice q A d := by
  have hA := s.pos
  have hM := q.setup.nonneg
  unfold Shot.price
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (q.setup.M*A^d) ?_).trans ?_
  · intro l hl
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hl
    have hg := ht.trans (mul_le_mul_of_nonneg_left
      (s.grid.increasing (Nat.succ_le_succ hl) (hu.trans hj)) (pow_nonneg hA.le _))
    rw [priceAt,← mul_div_assoc,div_le_iff₀ (s.grid.pos _)]
    exact (mul_le_mul_of_nonneg_right hg hM).trans_eq (by ring)
  · rw [nsmul_eq_mul,Nat.card_Ico]
    have hn : (↑(j-i):ℝ) ≤ q.setup.loss.K*A :=
      (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hj.le)).trans s.grid.count
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by unfold actionPrice; ring)


theorem price_at_contact {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a : Contact Y δ)
    (ht : a.S ≤ 1) : a.S / a.base^2 ≤ 4/a.S := by
  have ha := a.positive
  have hu : a.S ≤ 2*a.base := by
    have he : Real.exp (-a.S) ≤ 1/(a.S+1) := by
      rw [Real.exp_neg,one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
    rw [a.base_eq]
    have hc : 1/(a.S+1) ≤ 1-a.S/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_of_le_one_right ha.le ht]
    linarith only [he,hc]
  rw [div_le_div_iff₀ (sq_pos_of_pos a.base_pos) ha]
  linarith only [pow_le_pow_left₀ ha.le hu 2]

/-- Normalize by the actual reference resolvent at the last time, which
need not be a mesh point. -/
theorem arc_norm {Y : Type} [MeasurableSpace Y] (a b : Contact Y β) {d : ℕ}
    {X η C ε U Z p H T V : ℝ} (e : Envelope m A d K η C ε X)
    (hs : a.S ≤ 1) (ho : b.S ≤ a.S) (hu : 0 ≤ U) (hz : 0 ≤ Z)
    (hh : 0 ≤ H) (ht : 0 ≤ T) (hp : a.S*p ≤ actionPrice q A d) (hp' : 0 ≤ p)
    (hv : V ≤ 2*Z) (hV : 0 ≤ V) :
    let F := columnSize a C
    let Δ := a.S*Real.sqrt (ε/(10*q.setup.δ))
    let E := Real.exp (-η*A)
    a.S/a.base^2*(b.base^2*(H*(X^3)^2+T*(E*(2*X^3+E)))+
      F*(V*Δ+p*(responseGain m*U)*(F+Δ))) ≤
      4*(a.S*(X^7*(H+E*(T+Z))) + rowGain m A d C ε * U) := by
  intro F Δ E
  have hf : F = a.S*(C/β) := by unfold F columnSize; ring
  have ha := a.positive
  have hC := div_nonneg e.preimage q.beta.le
  have hG := responseGain_nonneg m
  have hX : 0 ≤ X := by linarith only [e.large]
  have hb := (Tariff.right b).trans (pow_le_pow_left₀ b.positive.le ho _)
  rw [hf]
  unfold Δ E
  refine (mul_le_mul_of_nonneg_right (price_at_contact a hs) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (inner_envelope ha hC (Real.sqrt_nonneg _) hG hu hz hh ht
    e.large (Real.exp_pos _).le e.decay e.column hb hp hv e.boundary) (by norm_num)

end Gauge
end Critical.Shield.Method.Vary
