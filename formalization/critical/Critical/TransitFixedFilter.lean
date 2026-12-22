import Critical.AnnulusFrozenCost
import Critical.TransitFixedSource
import Critical.TransitPointHeat
 
noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedFilterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} (h : s.Room w)
    (hj : j < s.grid.k) (z : ℕ → Ω) {a : HeatSymbol} (ha : Above h.symbol a)
    (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2)

local notation "t₀" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "c₀" => h.frozenFace hj

variable {τ K : ℝ} {hτ : 0 < τ}

private theorem preimage (a : HeatSymbol) {t : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (hs : τ ≤ t/16) (g : UnitTorusL2) {F : ℝ} (hf : ‖g‖ ≤ F) :
    Prefilter hτ (2/t*F) 0 (Screen.corr a t g) := by
  have he := heat_prefilter hτ (warm_pos ht) hs (boost a ht g)
  rw [heat_boost] at he
  exact he.mono (((boost a ht).le_opNorm _).trans (mul_le_mul
    (boost_norm _ _) hf (norm_nonneg _) (div_nonneg (by norm_num) ht.le))) le_rfl

theorem green_bound (hf : ‖f‖ ≤ K) :
    ‖green h hj z ha f‖ ≤ t₀ / (δ₀)*K :=
  ((green h hj z ha).le_opNorm _).trans (mul_le_mul
    (bound h hj z ha) hf (norm_nonneg _) (div_nonneg (s.grid.pos _).le
      (mul_nonneg (by norm_num) q.setup.pos.le)))

theorem prefilter (hs : τ ≤ t₀/16) (hf : Prefilter hτ K 0 f) :
    Prefilter hτ ((1+4/(δ₀))*K) 0 (adjusted h hj z ha f) := by
  have ht := s.grid.pos (j+1)
  have hd : 0 < δ₀ := mul_pos (by norm_num) q.setup.pos
  have hn : ‖f‖ ≤ K := by
    obtain ⟨g,hg,he⟩ := hf
    rw [sub_eq_zero.mp (norm_le_zero_iff.mp he)]
    exact ((torusFourierHeat _ hτ.le).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans hg)
  have hb := green_bound h hj z ha f hn
  rw [adjusted,shift,ContinuousLinearMap.sub_apply]
  refine (hf.sub ((preimage a ht hτ hs _ hb).sub
    (preimage h.symbol ht hτ hs _ hb))).mono ?_ (by norm_num)
  exact le_of_eq (by field_simp; ring)

theorem shifted_norm (hd : 0 < δ₀) (hu : δ₀ ≤ 1/8) :
    ‖adjusted h hj z (above hd hu h.symbol) f - f‖ ≤ ‖f‖/16 := by
  have ht := s.grid.pos (j+1)
  have hp := green_bound h hj z (above hd hu h.symbol) f le_rfl
  rw [adjusted,sub_right_comm,sub_self,zero_sub,norm_neg]
  refine (((shift (a:=pick hd hu h.symbol) h (j:=j)).le_opNorm _).trans
    (mul_le_mul (cost hd hu ht h.symbol) hp (norm_nonneg _)
      (div_nonneg (div_nonneg hd.le (by norm_num)) ht.le))).trans_eq ?_
  field_simp
  ring


end Reference
end Critical.Shield.Frozen
