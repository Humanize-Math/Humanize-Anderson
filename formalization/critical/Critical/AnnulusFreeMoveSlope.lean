import Critical.AlarmMoveTest
import Critical.TransitEndRitz

/-! A change of origin for a relatively bounded first variation.
The maximizing sequences at the two centers can be chosen independently. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout VaryMatrix
open scoped FixedMass InnerProductSpace Topology
local instance annularCplMaxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {x : UnitTorus} {A B D E : Hamiltonian}
    {a : RealAxis.HeatSymbol} {t δ K : ℝ} {S : Set UnitTorus} {p : UnitTorusL2}

private theorem unique_response (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form A) t δ)
    (hk : 0 ≤ K) (h : Local.RelativeInsertion a A t D K)
    {f g : ℕ → UnitTorusDomain}
    (hf : Local.Maximizing a A t S p f) (hgf : Local.Maximizing a A t S p g) :
    limUnder atTop (fun n => -Screen.form D (f n)) =
      limUnder atTop (fun n => -Screen.form D (g n)) := by
  let L := K*(2+4*(Local.value a A t S p + 1))
  have hz : Tendsto (fun n => -Screen.form D (f n) - (-Screen.form D (g n))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    let r := min 1 (ε/(|L|+1))
    have hr : 0 < r := by unfold r; positivity
    have hs : L*r < ε := by
      have hu : L < |L|+1 := by linarith only [le_abs_self L]
      exact (mul_lt_mul_of_pos_right hu hr).trans_le
        ((le_div_iff₀' (by positivity)).mp (min_le_right _ _))
    have hb (u : ℕ → UnitTorusDomain) (hu : Local.Maximizing a A t S p u) :
        ∀ᶠ n in atTop, Local.close a A t S p (u n) (r^2) := by
      filter_upwards [hu.2.eventually (lt_mem_nhds
        (show Local.value a A t S p-r^2 < Local.value a A t S p from
          sub_lt_self _ (by positivity)))] with n hn
      exact ⟨hu.1 n,by linarith only [hn]⟩
    filter_upwards [hb f hf,hb g hgf] with n hn hn'
    rw [Real.dist_eq,sub_zero,neg_sub_neg]
    exact (h.polar hn' hn ht hd hg hr (min_le_left _ _) hk).trans_lt hs
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((h.cauchy ht hd hg hk hf).tendsto_limUnder.sub
      (h.cauchy ht hd hg hk hgf).tendsto_limUnder) hz)

theorem Transports.variation (h : Transports x A B) (hD : Transports x D E)
    (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form A) t δ)
    (hg' : Screen.Lower a (Screen.form B) t δ)
    (hk : 0 ≤ K) (hc : Local.RelativeInsertion a B t E K) (R : ℝ) (y : UnitTorus) (p : UnitTorusL2) :
    Local.derivative a B t δ (testing R (y+x)) (torusTranslationIsometry x p) (Screen.form E) =
      Local.derivative a A t δ (testing R y) p (Screen.form D) := by
  let f := (Local.maximizing (testing R y) p ht hd hg).choose
  have hf : Local.Maximizing a A t (testing R y) p f :=
    (Local.maximizing (testing R y) p ht hd hg).choose_spec
  have he : Local.value a B t (testing R (y+x)) (torusTranslationIsometry x p) =
      Local.value a A t (testing R y) p :=
    (div_left_inj' ht.ne').mp (h.reading a ht R y p)
  have hf' : Local.Maximizing a B t (testing R (y+x))
      (torusTranslationIsometry x p) (fun n => relocate x (f n)) := by
    refine ⟨fun n => (relocate_supported x y R _).mpr (hf.1 n),?_⟩
    rw [he]
    apply hf.2.congr
    intro n
    rw [Local.trial,Local.trial,h.level a ht,relocate_coe,
      LinearIsometryEquiv.inner_map_map]
  have hi := unique_response ht hd hg' hk hc
    (Local.maximizing _ _ ht hd hg').choose_spec hf'
  unfold Local.derivative
  rw [dif_pos (And.intro ht (And.intro hd hg')),dif_pos (And.intro ht (And.intro hd hg)),hi]
  apply congrArg (fun u : ℝ => u/t)
  apply congrArg (limUnder atTop)
  funext n
  change -Screen.form E (relocate x (f n)) = -Screen.form D (f n)
  rw [Screen.form,Screen.form,hD _,relocate_coe,LinearIsometryEquiv.inner_map_map]

end Critical.Shield.Alarm
