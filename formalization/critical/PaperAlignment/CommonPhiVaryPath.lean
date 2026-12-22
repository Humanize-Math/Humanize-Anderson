import PaperAlignment.CommonPhiVaryPrincipal

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix RollingNoise.Six
open scoped ContinuousMap
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j ≤ a.grid.k)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {θ l : ℕ → ℝ} {y : ℕ → State} (hl : Tendsto l atTop (𝓝 L)) (hy : Tendsto y atTop (𝓝 x))
  (ht : Tendsto θ atTop (𝓝[≠] (0:ℝ))) (hx : 0 < x.2.1)
local notation "u₀" => input L x
local notation "uₙ" => fun i => input (l i) (y i)
local notation "u₁" => fun i => Prescribed.ray (l i) (y i) v (θ i)

include hy ht hx in
private theorem coupling_pair (v : State) :
    Tendsto (fun i => (along (y i) v (θ i)).2.1) atTop (𝓝 x.2.1) ∧
    ∀ᶠ i in atTop, x.2.1 ≤ (along (y i) v (θ i)).2.1 + (y i).2.1 ∧
      (along (y i) v (θ i)).2.1^2 - (y i).2.1^2 = θ i * v.2.1 := by
  have hh := hy.snd_nhds.fst_nhds
  have hp := (hh.pow 2).add ((ht.mono_right nhdsWithin_le_nhds).mul_const v.2.1)
  rw [zero_mul,add_zero] at hp
  have he : Tendsto (fun i => (along (y i) v (θ i)).2.1) atTop (𝓝 x.2.1) := by
    simpa only [Real.sqrt_sq hx.le] using hp.sqrt
  refine ⟨he,?_⟩
  filter_upwards [(he.add hh).eventually (lt_mem_nhds (lt_add_of_pos_right _ hx)),
    hp.eventually (lt_mem_nhds (sq_pos_of_pos hx))] with i hi hu
  exact ⟨hi.le,by rw [along,Real.sq_sqrt hu.le,add_sub_cancel_left]⟩

include hl hy ht hx in
theorem moving_ray (v : State) : Chord θ (fun i => Prescribed.ray (l i) (y i) v (θ i)) uₙ u₀ (direction x v) := by
  obtain ⟨hg,hh⟩ := coupling_pair hy ht hx v
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hn : ∀ᶠ i in atTop, θ i ≠ 0 := ht.eventually self_mem_nhdsWithin
  have hs : Tendsto (fun i => (θ i)⁻¹ • ((along (y i) v (θ i)).2.1-(y i).2.1)) atTop
      (𝓝 (v.2.1 / (2*x.2.1))) := by
    rw [two_mul]
    refine ((tendsto_const_nhds (x:=v.2.1)).div (hg.add hy.snd_nhds.fst_nhds)
      (add_pos hx hx).ne').congr' ?_
    filter_upwards [hh,hn] with i hi ht
    rw [Pi.div_apply,smul_eq_mul,div_eq_iff (hx.trans_le hi.1).ne',mul_assoc,mul_comm (_ - _),←sq_sub_sq,hi.2,
      inv_mul_cancel_left₀ ht]
  have hc : Tendsto (fun i => (y i).1+θ i*v.1) atTop (𝓝 x.1) := by
    simpa only [zero_mul,add_zero] using hy.fst_nhds.add (ht'.mul_const v.1)
  have hk : Tendsto (fun i => (y i).2.2+θ i • v.2.2) atTop (𝓝 x.2.2) := by
    simpa only [zero_smul,add_zero] using hy.snd_nhds.snd_nhds.add
      (ht'.smul (tendsto_const_nhds (x := v.2.2)))
  have ht'' : Tendsto (fun i => -(l i+θ i)) atTop (𝓝 (-L)) := by
    simpa only [add_zero] using (hl.add ht').neg
  refine ⟨hn,ht''.prodMk_nhds ((hc.prodMk_nhds (hg.prodMk_nhds hk)).prodMk_nhds tendsto_const_nhds),
    hl.neg.prodMk_nhds (hy.prodMk_nhds tendsto_const_nhds),?_⟩
  refine ((tendsto_const_nhds (x:=(-1:ℝ))).prodMk_nhds
    (((tendsto_const_nhds (x:=v.1)).prodMk_nhds (hs.prodMk_nhds
      (tendsto_const_nhds (x:=v.2.2)))).prodMk_nhds (tendsto_const_nhds (x:=(0:State))))).congr' ?_
  filter_upwards [hn] with i hi
  generalize y i = y₀
  rcases y₀ with ⟨c,g,G⟩
  simp only [Prescribed.ray,input,along,Prod.mk_sub_mk,Prod.smul_mk,neg_sub_neg,add_sub_cancel_left,
    sub_self,smul_zero,smul_eq_mul,inv_mul_cancel_left₀ hi,inv_smul_smul₀ hi]
  congr 1
  field_simp

include hy ht hx in
theorem moving_distance (v : State) (l : ℕ → ℝ) :
    ∀ᶠ i in atTop, dist (Prescribed.ray (l i) (y i) v (θ i)) (input (l i) (y i)) ≤ |θ i| * speed x v := by
  filter_upwards [(coupling_pair hy ht hx v).2] with i hi
  have hh : |(along (y i) v (θ i)).2.1 - (y i).2.1| ≤ |θ i| * (|v.2.1|/x.2.1) := by
    rw [← mul_div_assoc,le_div_iff₀ hx,← abs_mul]
    refine (mul_le_mul_of_nonneg_left hi.1 (abs_nonneg _)).trans_eq ?_
    rw [← abs_of_nonneg (hx.le.trans hi.1),← abs_mul,mul_comm,← sq_sub_sq,hi.2]
  rw [speed,mul_max_of_nonneg _ _ (abs_nonneg _),mul_one,
    mul_max_of_nonneg _ _ (abs_nonneg _),mul_max_of_nonneg _ _ (abs_nonneg _)]
  rw [Prescribed.ray,input,input,Prod.dist_eq,Prod.dist_eq,dist_self]
  refine max_le_max ?_ (max_le ?_ (le_max_of_le_left (by positivity)))
  · rw [Real.dist_eq,neg_sub_neg,abs_sub_comm,add_sub_cancel_left]
  rw [along,Prod.dist_eq,Prod.dist_eq]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  · rw [Real.dist_eq,add_sub_cancel_left,abs_mul]
  · rw [Real.dist_eq];exact hh
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]

end PhiPlane
end Critical.Shield.Prescribed
