import Critical.TransitFixedReading
import Critical.TransitHeatPrepared
import Critical.TransitCloudRun
import Critical.TransitCloudPolynomial
 
noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedSingleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} 
open Shot.Backheat Room
open scoped ContinuousMap

private theorem scale_window_reading {t a F δ G U Z p P H T L E Y : ℝ} (ht : 0 < t)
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

private theorem raw_price {i d : ℕ} (hj : j < s.grid.k)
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

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "d₀" => h.frozenFace (hi.trans hj)
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)


theorem single_local {G : KineticMatrix} (hG : matrixCube G (1/8)) (ha₀ : Above h.symbol (matrixHeat G hG))
    {Q : ℕ → C(UnitTorus,ℝ)} {d n l : ℕ} {C ε Z U b η D κ H : ℝ}
    (hk : FrozenWindow s d n b K η C ε D κ l) (he : 0 ≤ ε) (hb : 0 ≤ b)
    (hU : 0 ≤ U) (hZ : 0 ≤ Z) (ht : t₀ ≤ A^d*t₁) (ha : A*t₁ ≤ t₀)
    (hv : ‖V j-V i‖ ≤ 2*Z) (x y : UnitTorus)
    (hy : 24*(aperture A n*Real.sqrt t₀)+dist x y ≤ H)
    (hx : h.FrozenVacant z x (aperture A n*Real.sqrt t₀) (t₁/8) i j)
    (hm : Active s Q x (aperture A n*Real.sqrt t₀) i j (fun _ => responseGain m*U))
    (hu : V j-V i = ∑ l ∈ Finset.Ico i j, s.update l (Q l)) :
    let T := sandwich (d₀) z v.2.1 (V i)
    let Y := Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1))) T y H)
    let X := A^(d+2)
    ‖tested h hj z ha₀ v (V j) x‖ ≤
      t₀*(X^7*(Y+Real.exp (-η*A)*(‖T‖+Z))) + rowGain m A d C ε * U := by
  intro T Y X
  have hp := hk.drift
  have hi' := hi.trans hj
  have hR : Real.sqrt t₀ ≤ aperture A n*Real.sqrt t₀ :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) ((by norm_num : (1:ℝ) ≤ 2).trans hk.length)
  have hr := inserted_window h hj z v hi' V hG ha₀ hk.kernel hk.nonneg
    (Real.sqrt_le_one.mpr (s.grid.unit _ hj)) (hk.period hj) hi.le hR hb (hk.localized hj)
    he hx hk.order (hk.image hj ha x) (hk.approximate h hj hG ha₀ z x) hy
    (hk.size h hj hi' hi.le ht) (hk.error h hj hi' hi.le ht z (matrixHeat G hG)) hm hu
  have hh : payment s i j (fun _ => responseGain m*U) =
      Shot.price s i j * (responseGain m*U) := by
    rw [payment,Shot.price,Finset.sum_mul]
  have hF : columnSize (h.frozenFace hj) C = t₀*(C/β) := by
    rw [columnSize,h.frozen_time hj]; ring
  dsimp only at hr
  rw [hh,hF] at hr
  have hd : (d₀).base^2 ≤ t₀^2 := by
    refine (Tariff.right (d₀)).trans ?_
    rw [h.frozen_time hi']
    exact pow_le_pow_left₀ (s.grid.pos _).le
      (s.grid.increasing (Nat.succ_le_succ hi.le) hj) 2
  exact hr.trans (scale_window_reading (s.grid.pos _) (div_nonneg hp.preimage q.beta.le)
    (Real.sqrt_nonneg _) (responseGain_nonneg m) hU hZ (Real.sqrt_nonneg _)
    (norm_nonneg _) hp.large (Real.exp_pos _).le hp.decay hp.column hd
    (raw_price hj ht) hv hp.boundary)


end Reference
end Critical.Shield.Frozen
