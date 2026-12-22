import PaperAlignment.TwinObserve
import PaperAlignment.TwinStability
import PaperAlignment.TwinMomentFinal
import PaperAlignment.TwinMeasured
import PaperAlignment.TwinCosts
import PaperAlignment.WaveAverageTscaled
import PaperAlignment.ShapeSeparation

/-! The two-copy reconstruction on a common sequence of finite records.
The matrix and variance of the native RG section are used only inside
the proof. Neither enters the definition of the law statistic. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout Waves
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

namespace Twin

def Admissible (μ : Law) (j k : ℕ) :=
  Modes.matrixCube (matrix μ j k) (1/32) ∧
  1/(18*scale k) ≤ clippedVariance μ j k ∧
  clippedVariance μ j k ≤ (4*Real.pi^2/Single.beta j+1)/scale k ∧ 1 ≤ Y μ j k

def Prices (j : ℕ) :=
  ∀ᶠ k in atTop, ∃ M : ℝ, 1 ≤ M ∧
    (∀ l ∈ insert (0 : Grid 4) directions, diagPrice j k l ≤ M) ∧
    ∀ μ ρ : Law, Paper.BL.ld μ ρ ≤ Real.exp (-(Single.alpha/4)*scale k) →
      M*Paper.BL.ld μ ρ ≤ 1/(scale k)^3

end Twin

namespace Trajectory.Chart.WaveRow
open FirstContact Single Shield Method Reset Reset.Comparison
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u : ℝ} {j : ℕ} (a : WaveRow φ W j u)
  [StandardBorelSpace Ω] [Nonempty Ω]

include a in
theorem two_copy_rate (hp : Twin.Prices j) (z : ℝ) :
    ∃ D δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
    Twin.Admissible (Shape.laws φ W u z) j k ∧
    |Twin.reading (Shape.laws φ W u z) j k - (u+Shape.correction φ)| ≤
      (shiftPrice 1+1)*Twin.slack D δ (scale k) := by
  have ha : 0 < Single.alpha := by unfold Single.alpha; norm_num
  obtain ⟨i,b,x,hi,hb,hclose⟩ := a.p.exponential_records (Shape.family φ W u).windowLimit ha z
  obtain ⟨D,δ,hd,h⟩ := a.shifted_of_measurements a.kinetic_shift a.variance_shift i b x hi hb
  have hr := a.q.twin_read φ W u a.p.d a.s a.m a.hb a.hβ a.hi a.hn
    a.p.comparison.single (a.q.genuine φ W u a.p.continuation) a.ha
    (a.p.ranges.available a.s a.m a.ha.basis) i b x hi hb
  let A := 4*Real.pi^2/Single.beta j
  have h₆ := record_six W φ a.m a.q.L a.p.B a.g.moving a.g.profiles (A+1)
  have he := record_scaled W φ a.m a.q.L a.p.B a.g.moving a.g.profiles
  have hs := (Twin.slack_zero D hd).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100))
  refine ⟨D,δ,hd,?_⟩
  filter_upwards [h,hclose,hr,h₆,he,clock_window j (D:=D) (t:=u+Shape.correction φ) hd,
    hp,hs,scale_tendsto.eventually (eventually_ge_atTop (2*A))]
    with k hk hl hu h6 hm hw hpr hsmall hlarge
  obtain ⟨n,⟨w,hG,hy,hc,hg,hv⟩,hld,hu'⟩ := (hk.and (hl.and hu)).exists
  obtain ⟨K,hK,hρ,hread⟩ := hu' w.r w.h w.ht w.hp w.hd w.w w.hw
  obtain ⟨M,hM,ht,hcost⟩ := hpr
  have hG' : Modes.matrixCube (a.nativeTensor w) (1/32) :=
    fun l r => (hG l r).trans (by norm_num)
  obtain ⟨hlo,hup⟩ := hw hG' hy hc
  have hn : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hn' := scale_pos k
  have hd' : |D| * scale k^(-δ) ≤ Twin.slack D δ (scale k) := by
    unfold Twin.slack
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hsmall' : Twin.slack D δ (scale k) ≤ 1/100 := le_of_lt hsmall
  have hbound := Twin.upper hn (hd'.trans (hsmall'.trans (by norm_num))) hup hv
  obtain ⟨hX,hI,h₆'⟩ := h6 _ w.r w.h w.ht w.hp w.hd w.w w.hw w.v hbound
  have hfit := (hm _ w.r w.h w.ht w.hp w.hd w.w w.hw w.v).2.2
  obtain ⟨hg',hv'⟩ := Twin.observation w.v (Shield.law P) hM ht (hcost _ _ hld) hK hρ
    (fun l h => (hfit l h).1) (hread w.v w.hv) hX hI h₆'
  have hupp : a.nativeVariance w ≤ 1/2 := by
    refine hup.trans ((div_le_iff₀ hn').mpr ?_)
    change 2*A ≤ scale k at hlarge
    change A ≤ _
    linarith only [hlarge]
  obtain ⟨hcube,hlow,hhigh,hY,herr⟩ :=
    Twin.stability hn hsmall' hG hlo hupp hup hg hv hg' hv'
  refine ⟨⟨hcube,hlow,hhigh,hY⟩,?_⟩
  have hclock := hc.trans ((mul_le_mul_of_nonneg_right (le_abs_self D)
    (by positivity : 0 ≤ scale k^(-δ))).trans hd')
  unfold Twin.reading Twin.Y
  rw [add_mul,one_mul]
  exact (abs_sub_le _ (Waves.clock (centerClock (a.nativeTensor w) (a.nativeVariance w)) -
      2*Single.beta j*scale k) _).trans
    (add_le_add (by rw [sub_sub_sub_cancel_right];exact herr) hclock)

end Trajectory.Chart.WaveRow
end Critical
end
