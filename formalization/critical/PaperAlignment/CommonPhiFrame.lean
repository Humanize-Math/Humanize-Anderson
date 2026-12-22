import PaperAlignment.CommonPhiEnvelope

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance commonPhiFrameFact1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonPhiFrameFact2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance commonPhiFrameFact3 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 720000
namespace Shadow

/-! Each test window comes with its actual earlier layers and a real
low-energy vector. The marks and the effective energy are evaluated at
the original deterministic center. -/

structure Frame (δ g : ℝ) (K : ℕ → ℝ) where
  w : Window
  gap : Screen.Lower w.a (Screen.form w.A) w.t δ
  j : ℕ
  p : Ray w (4/3*δ)
  real : unitTorusL2Conjugation p.low.u = p.low.u
  microscopic : ∀ k, j ≤ k → w.t * free_energy p.low.u ≤ K k
  earlier : ℕ → Step w δ
  phase : ℝ
  phase_mem : phase ∈ Icc (1/(1+g)) 1
  time : ∀ i, i+1 ≤ j → (earlier i).ratio = phase/(1+g)^i

namespace Frame
variable {δ g J α c γ : ℝ} {K : ℕ → ℝ} {a : ℕ → Frame δ g K}
  {l : Direct.List} {E : ℕ → ℕ → ℝ} {u : ℕ → ℝ} {ha : 0 < α}
  {e : EuclideanRealL2}

def history (hg : 0 < g) (hj : Tendsto (fun n => (a n).j) atTop atTop)
    (hp : 0 < γ) (hγ : Tendsto (fun n => (a n).phase) atTop (𝓝 γ)) :
    History (fun n => (a n).w) δ where
  level i n := (a n).earlier i
  time i := γ/(1+g)^i
  positive i := div_pos hp (pow_pos (add_pos zero_lt_one hg) i)
  vanishes := tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < 1+g by linarith only [hg]))
  ratio i := (hγ.div_const _).congr' ((hj.eventually (eventually_ge_atTop (i+1))).mono
    (fun n hn => ((a n).time i hn).symm))

def price {b : Window} (x : Step b δ) (ha : 0 < α) (c : ℝ) (k : RareWeakPDETest) :=
  max |x.mark ha.le k.asLp ^ 2 - c*‖k.asLp‖^2| (x.cost ha.le k.asLp)

def Sampled (a : ℕ → Frame δ g K) (ha : 0 < α) (l : Direct.List)
    (E : ℕ → ℕ → ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ (i j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    price ((a n).earlier j) ha (u n) (l.probe i) ≤ E i j + ε

theorem norm_known (h : Lift (fun n => (a n).p) e)
    (hd : 0 < δ) (hg : 0 < g) (hj : Tendsto (fun n => (a n).j) atTop atTop)
    (hp : 0 < γ) (hγ : Tendsto (fun n => (a n).phase) atTop (𝓝 γ))
    (hc : c ∈ Icc (0:ℝ) J) (hu : Tendsto u atTop (𝓝 c))
    (small : ∀ i, Tendsto (E i) atTop (𝓝 0)) (x : Sampled a ha l E u) :
    1 ≤ J*‖e‖^2 := by
  let y := history hg hj hp hγ
  have hm (i) : y.Marks ha.le (l.probe i).asLp c := by
    apply rareIteratedLimit_tendsto_iff.mpr
    intro ε hε
    have hh : 0 < ε/3 := by positivity
    filter_upwards [(small i).eventually (gt_mem_nhds hh)] with j hj
    filter_upwards [x i j _ hh,
      Metric.tendsto_nhds.mp (hu.mul_const (‖(l.probe i).asLp‖^2)) (ε/3) hh] with n hn h₀
    refine (dist_triangle _ (u n * ‖(l.probe i).asLp‖^2) _).trans_lt ?_
    rw [Real.dist_eq]
    exact (add_le_add (max_le_iff.mp hn).1 h₀.le).trans_lt (by linarith only [hj])
  have hl (i) : y.Light ha.le (l.probe i).asLp := by
    intro ε hε
    apply Filter.eventually_curry_iff.mpr
    filter_upwards [(small i).eventually (gt_mem_nhds (half_pos hε))] with j hj
    filter_upwards [x i j _ (half_pos hε)] with n hn
    exact (max_le_iff.mp hn).2.trans (by linarith only [hj])
  have he := recover (x := y) h hd l ha.le hc.1 hm hl
  exact he.symm.le.trans (mul_le_mul_of_nonneg_right hc.2 (sq_nonneg _))

theorem norm_bound (h : Lift (fun n => (a n).p) e)
    (hd : 0 < δ) (hg : 0 < g) (hJ : 1 ≤ J) (hu : ∀ n, u n ∈ Icc (0:ℝ) J)
    (small : ∀ i, Tendsto (E i) atTop (𝓝 0))
    (x : Tendsto (fun n => (a n).j) atTop atTop → Sampled a ha l E u) :
    1 ≤ J*‖e‖^2 := by
  by_cases hk : ∃ k : ℕ, ∃ᶠ n in atTop, (a n).j ≤ k
  · obtain ⟨k,hk⟩ := hk
    obtain ⟨ρ,hρ,hk⟩ := extraction_of_frequently_atTop hk
    have hh := (h.sub hρ).unit (C := K k) (.of_forall fun n => (a (ρ n)).microscopic k (hk n))
    rw [hh,one_pow,mul_one]
    exact hJ
  have hj : Tendsto (fun n => (a n).j) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [not_frequently.mp (fun h => hk ⟨k,h⟩)] with n hn
    exact (lt_of_not_ge hn).le
  obtain ⟨γ,hγ,t,ht,h₁⟩ := isCompact_Icc.tendsto_subseq (fun n => (a n).phase_mem)
  obtain ⟨c,hc,r,hr,h₂⟩ := isCompact_Icc.tendsto_subseq (fun n => hu (t n))
  have hp := (one_div_pos.mpr (add_pos zero_lt_one hg)).trans_le hγ.1
  have h₃ := (ht.comp hr).tendsto_atTop
  refine norm_known (a := a ∘ (t ∘ r)) (ha := ha) (l := l) (u := u ∘ (t ∘ r))
    (h.sub (ht.comp hr)) hd hg (hj.comp h₃) hp (h₁.comp hr.tendsto_atTop) hc h₂ small ?_
  exact fun i j ε hε => h₃.eventually (x hj i j ε hε)

end Frame

end Shadow
end Critical.Shield.Alarm.Selection
