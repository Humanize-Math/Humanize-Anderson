import Critical.AlarmMassTheta

/-! Uniformity under a varying reference matrix. No prescribed
rate of convergence of the matrix to the identity is required. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory PAM4D FixedMass Finset Modes Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def heatTrace (a : RealAxis.HeatSymbol) (t : ℝ) :=
  ∑' k : Grid 4, freeHeatSymbol t (a.ω k)

def normalized (a : RealAxis.HeatSymbol) (t : ℝ) := t^2 * heatTrace a t

def continuum : ℝ := 1/(16*Real.pi^2)

theorem heat_summable {t : ℝ} (ht : 0 < t) (a : RealAxis.HeatSymbol) :
    Summable (fun k : Grid 4 => freeHeatSymbol t (a.ω k)) := by
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ (heat_sum (half_pos ht) 1)
  exact fun k => Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left (a.lower k) ht.le])

theorem trace_sandwich {t δ : ℝ} (ht : 0 < t) (hd : 0 ≤ δ) (hu : δ < 1)
    (a : RealAxis.HeatSymbol)
    (h : ∀ k, |a.ω k - massiveFrequency 1 k| ≤ δ*massiveFrequency 1 k) :
    t^2 * scalarTrace ((1+δ)*t) ≤ normalized a t ∧
    normalized a t ≤ t^2 * scalarTrace ((1-δ)*t) := by
  have hp := sub_pos.mpr hu
  constructor
  · refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum ?_
      (heat_sum (by positivity) 1) (heat_summable ht a)) (sq_nonneg _)
    intro k
    exact Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (h k)).2 ht.le])
  · refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum ?_
      (heat_summable ht a) (heat_sum (by positivity) 1)) (sq_nonneg _)
    intro k
    exact Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (h k)).1 ht.le])

variable {I : Type*} {l : Filter I} {t d : I → ℝ} {a : I → RealAxis.HeatSymbol}

theorem scalar_scaled (ht : Tendsto t l (𝓝[>] 0)) (hd : Tendsto d l (𝓝 1)) :
    Tendsto (fun i => (t i)^2 * scalarTrace (d i*t i)) l (𝓝 continuum) := by
  have hv := (tendsto_nhdsWithin_iff.mp ht)
  have he := hd.eventually (lt_mem_nhds zero_lt_one)
  have hm : Tendsto (fun i => d i*t i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [one_mul] using hd.mul hv.1,?_⟩
    filter_upwards [hv.2,he] with i hi hi'
    exact mul_pos hi' hi
  have hh := (scalar_limit.comp hm).div (hd.pow 2) (by norm_num)
  rw [one_pow,div_one] at hh
  refine hh.congr' ?_
  filter_upwards [he] with i hi
  change (d i*t i)^2*scalarTrace (d i*t i)/(d i)^2 = _
  rw [mul_pow,mul_assoc,mul_div_cancel_left₀ _ (by positivity)]

theorem heat_limit (ht : Tendsto t l (𝓝[>] 0)) (hd : Tendsto d l (𝓝 0))
    (h : ∀ᶠ i in l, 0 ≤ d i ∧ ∀ k, |(a i).ω k - massiveFrequency 1 k| ≤
      d i*massiveFrequency 1 k) :
    Tendsto (fun i => normalized (a i) (t i)) l (𝓝 continuum) := by
  have hp := hd.const_add 1
  have hm := hd.const_sub 1
  rw [add_zero] at hp
  rw [sub_zero] at hm
  have hb := (tendsto_nhdsWithin_iff.mp ht).2
  have he := hd.eventually (gt_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (scalar_scaled ht hp) (scalar_scaled ht hm) ?_ ?_
  · filter_upwards [hb,he,h] with i h₁ h₂ h₃
    exact (trace_sandwich h₁ h₃.1 h₂ _ h₃.2).1
  · filter_upwards [hb,he,h] with i h₁ h₂ h₃
    exact (trace_sandwich h₁ h₃.1 h₂ _ h₃.2).2

def deviation (G : KineticMatrix) := 4 * (∑ i, ∑ j, |G i j - (1:KineticMatrix) i j|)

theorem deviation_limit {G : I → KineticMatrix} (h : Tendsto G l (𝓝 1)) :
    Tendsto (fun i => deviation (G i)) l (𝓝 0) := by
  have hc : Continuous deviation := by unfold deviation; fun_prop
  simpa only [deviation,sub_self,abs_zero,sum_const_zero,mul_zero,Function.comp_def] using
    (hc.tendsto 1).comp h

theorem deviation_bound (G : KineticMatrix) (a : RealAxis.HeatSymbol)
    (h : a.ω = matrixSymbol G) :
    0 ≤ deviation G ∧ ∀ k, |a.ω k - massiveFrequency 1 k| ≤ deviation G*massiveFrequency 1 k := by
  let e := ∑ i, ∑ j, |G i j - (1:KineticMatrix) i j|
  have he : 0 ≤ e := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hs : matrixCube G e := by
    intro i j
    refine (single_le_sum (f := fun z => |G i z - (1:KineticMatrix) i z|)
      (fun _ _ => abs_nonneg _) (mem_univ j)).trans ?_
    exact single_le_sum (f := fun z => ∑ y, |G z y - (1:KineticMatrix) z y|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  have hp : 0 ≤ deviation G := mul_nonneg (by norm_num) he
  refine ⟨hp,fun k => ?_⟩
  rw [h]
  exact (hs.bound he k).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) hp)

end Critical.Shield.Alarm.Mass
