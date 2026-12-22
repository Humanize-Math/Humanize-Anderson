import PaperAlignment.ShapeSolveAccount
import Critical.SpatialWindowPulse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpDiscountFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 96000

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


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open ShapeGauges TwoLoop.Return.FinitePart
local notation "Shape₀" => Set.Icc (0:ℝ) 1
namespace Board
theorem shapeModest (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ {φ : UnitTorusMollifier} (s : Gauge W φ m B A), ((s.grid.k:ℝ)+1)*2 ≤ Real.exp (2*A) := by
  filter_upwards [eventually_ge_atTop (2*q.setup.loss.K+2)] with A ha φ s
  rw [two_mul,Real.exp_add]
  have hp := Real.add_one_le_exp A
  have hh := q.setup.loss.pos
  exact le_trans (b:=(2*q.setup.loss.K+2)*(A+1))
    (by linarith only [s.grid.count,hh,s.pos])
    (mul_le_mul (by linarith only [ha,hp]) hp (by linarith only [s.pos]) (Real.exp_pos _).le)

theorem shapeBuffer (m : Method q.setup) (φ ψ : UnitTorusMollifier) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} (tₛ : Shape₀) {s : Gauge W (segment φ ψ tₛ.1 tₛ.2) m B A} {w : Input}
      (_d : Board s w N θ M) {j l : ℕ}, j < Tangent.Radii.count N A θ →
        l ∈ between s N θ j → s.buffer ≤ κ*Real.sqrt (s.grid.t (l+1)) := by
  have hm := Real.tendsto_exp_atTop.comp
    (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<100))
  filter_upwards [hm.eventually (eventually_ge_atTop (2*bufferFactor m (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)/κ))]
    with N he A θ M tₛ s w d j l hj hl
  have hx : 2*bufferFactor m (segment φ ψ tₛ.1 tₛ.2) ≤ Real.exp (Real.log N/100)*κ := (div_le_iff₀ hκ).mp he
  have hu := (s.scheduled d.fit d.small hj.le).arc.2.trans
    (s.grid.logPoint_mono (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1))
  have hl' : l+1 ≤ s.grid.k := d.between_lt hj hl
  rw [Mesh.logPoint,min_eq_left hl'] at hu
  have ht := (Real.log_le_log_iff (d.fit.pos hj.le) (Real.sqrt_pos.mpr
    (s.grid.pos _))).mp hu
  have hphase : -A + Real.log N/100 ≤ Tangent.Radii.phase N A θ j := by
    rw [←d.fit.time_zero]
    unfold Tangent.Radii.phase
    rw [Nat.cast_zero,sub_zero]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (sub_le_self _ (Nat.cast_nonneg _)) d.fit.width.le) _
  refine (buffer_small s (lt_of_lt_of_le (Nat.succ_pos _) hl')).trans ?_
  refine le_trans (b:=κ*(Real.exp (-A + Real.log N/100)/2)) ?_
    (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hphase)
      (by norm_num : (0:ℝ) ≤ 2)).trans ((d.fit.brackets hj.le).1.trans ht)) hκ.le)
  rw [Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left hx (Real.exp_pos (-A)).le]

end Board

namespace Room
open Tangent Even
variable {κ : ℝ}

theorem shapeDiscountFee (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ)
    (hκ : 0 < κ) (D v : ℕ) :
    ∀ᶠ A in atTop, ∀ {φ : UnitTorusMollifier} {s : Gauge W φ m B A} {w : Input} {l j : ℕ} {c : ℝ} (h : s.Room w),
      h.FrozenCells j κ (256*((c+1)+2)) → l < j → j ≤ s.grid.k →
      s.buffer ≤ κ*Real.sqrt (s.grid.t (l+1)) → h.FrozenDiscount l (D+offsetDegree κ A) v c := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑v) 1
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [Even.flexible_fee hκ (D+v+1),ball_power hκ,ht,eventually_gt_atTop (1:ℝ)] with A hE hw hg hA
  intro φ s w l j c h hr hl hj hb a ha F hf hp x
  have hu := s.pos
  have hdeg : A^(D+offsetDegree κ A+v) ≤ A^(D+v+1)*Real.exp (offsetGain κ*A) := by
    rw [add_right_comm,pow_add,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (degree_range hκ hA).2 (by positivity)
  have hv : A^v ≤ Real.exp A := by
    simpa only [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←div_eq_mul_inv,
      div_le_one (Real.exp_pos _)] using hg
  let b := (A^v)⁻¹*a
  have hn : 0 ≤ b := by unfold b; positivity
  have hi : Pieces W (κ*Real.sqrt (s.grid.t (l+1))) 128 F (A^(D+offsetDegree κ A+v)*b)
      (Real.exp ((c+1)*A)*b) ((A^36)⁻¹*b) := by
    unfold b
    rw [pow_add,mul_assoc,mul_inv_cancel_left₀ (by positivity : A^v ≠ 0)]
    have hh := pieces_mono hp (hw _)
    obtain ⟨Λ,m₀,π,Y,R,hY,hy,h₁,h₂,h₃,h₄,h₅⟩ := hh
    refine ⟨Λ,m₀,π,Y,R,hY,hy,h₁,h₂,fun i => (h₃ i).mono ?_,h₄.mono (le_of_eq ?_),h₅⟩
    · rw [add_mul,one_mul,Real.exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (show a ≤ Real.exp A*((A^v)⁻¹*a) by
        rw [←mul_assoc, ←div_eq_mul_inv]
        exact le_mul_of_one_le_left ha ((one_le_div (by positivity)).mpr hv))
        (Real.exp_pos _).le
    rw [pow_add,mul_inv, mul_assoc]
  have h' := hr.frozen_touch_fee hl hj hb hf x hn hi (hE _ hdeg hn)
  rwa [show (A^32)⁻¹*b=(A^(32+v))⁻¹*a by unfold b;rw [pow_add,mul_inv,mul_assoc]] at h'


open Shot.Backheat

theorem shapeFlexible (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {χ : ℝ}
    (hχ : 0 < χ) (a : ℕ) (n : ℕ) (hf : 1 ≤ f) :
    ∀ᶠ A in atTop, ∀ (tₛ : Shape₀) {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ.1 tₛ.2) m B A} {w : Input} {l k : ℕ}
    {v : Input} {U : (ℕ → Ω) → UnitTorusOperator} {σ c H u : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
    {η b₀ ε D κ K C : ℝ} {o : ℕ} {E : Set (ℕ → Ω)} (h : s.Room w)
    (hl : l < k) (hk : k ≤ s.grid.k),
    μ ≤ ν₀ → 0 < σ → 0 ≤ H → σ*‖kinetic v.2.1‖ ≤ Real.exp (c*A)*H →
    A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (l+1) → 0 ≤ ε → 0 ≤ b₀ → c+26 ≤ η →
    FrozenWindow s (f+2+2*(4*n)) n b₀ K η C ε D κ o →
    MeasurableSet E → (∀ᵐ z ∂μ, z ∉ E →
      Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n (f+2+2*(4*n)) A) →
    h.FrozenCells k χ (256*((u+1)+2)) → s.buffer ≤ χ*Real.sqrt (s.grid.t (l+1)) →
    h.FrozenTickets (hl.trans_le hk) f n (a+Even.offsetDegree χ A) u c H σ μ E v U →
    Guard μ (fun x => h.frozen_touch l x \ E)
      (fun z x => σ*‖h.frozenVectorRate l z v (U z) x‖) ((A^32)⁻¹*H) := by
  let d := f+2+2*(4*n)
  let p := (d+2)*(6*n+7)
  filter_upwards [shape_account W φ ψ m B, Board.shapeModest (W:=W) (B:=B) m,
    Board.loss_eventually d p n, shapeDiscountFee W m B hχ a (Board.order d p)]
    with A ha hm hprice hdis tₛ s w l k v U σ c H u μ hμ η b₀ ε D κ K C o E h hl hk
      hm' hs hh hv ht he hb hη hp hE hc hcell hbuffer hdata
  have hd : h.FrozenDiscount l (a+Even.offsetDegree χ A) (Board.order d p) u := hdis h hcell hl hk hbuffer
  exact (frozen_choices_bound (ha tₛ s) (hm s) hm' hs hh hv (hl.trans_le hk)
    hl.le hf ht he hb hp hE hc hd hdata).mono (hprice hh hη)

end Room
end Gauge
end Critical.Shield.Method.Vary
end
