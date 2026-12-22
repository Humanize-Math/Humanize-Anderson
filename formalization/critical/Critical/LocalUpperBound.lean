import Critical.LocalUpperForm
import Critical.LocalUpperRange

/-! Comparing on a smaller compression gives a one-sided error for each
field. Monotonicity then charges the compression error only once. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Local

/-- An admissible test on the full domain can be localized with loss
at most εt. It suffices to do this for tests with positive trial value. -/
def Ritz (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t ε : ℝ)
    (S T : Set UnitTorus) (p : UnitTorusL2) : Prop :=
  ∀ u : UnitTorusDomain, Screen.Supported u T → 0 < trial a A t p u →
    ∃ v, Screen.Supported v S ∧ trial a A t p u ≤ trial a A t p v + ε*t

theorem Ritz.compare {a : RealAxis.HeatSymbol} {A : Hamiltonian} {t ε δ : ℝ}
    {S T : Set UnitTorus} {p : UnitTorusL2} (h : Ritz a A t ε S T p)
    (ht : 0 < t) (hd : 0 < δ) (he : 0 ≤ ε) (hg : Screen.Lower a (Screen.form A) t δ) :
    reading a A t T p ≤ reading a A t S p + ε := by
  rw [reading,div_le_iff₀ ht,add_mul,reading,div_mul_cancel₀ _ ht.ne']
  apply csSup_le ⟨0,zero a A t T p⟩
  rintro _ ⟨u,hu,rfl⟩
  rcases le_or_gt (trial a A t p u) 0 with hz|hz
  · exact hz.trans (add_nonneg (le_csSup (bounded S p ht hd hg) (zero a A t S p))
      (mul_nonneg he ht.le))
  obtain ⟨v,hv,hh⟩ := h u hu hz
  exact hh.trans (add_le_add (test S p ht hd hg hv) le_rfl)

end Local

theorem FormError.score_compression {Z : Type} [MeasurableSpace Z]
    (p : Probes) (b : Sample Z) {u v : Z} {t η ε δ K R ρ : ℝ} {y : UnitTorus}
    {a : RealAxis.HeatSymbol} (h : FormError (b.A u) (b.A v) t η (testing ρ y))
    (ht : 0 < t) (hd : 0 < δ) (he : 0 ≤ η) (hε : 0 ≤ ε) (hr : ρ ≤ R)
    (ga : Screen.Lower a (Screen.form (b.A u)) t δ)
    (gb : Screen.Lower a (Screen.form (b.A v)) t δ)
    (hk : ∀ i, ‖p.p i y‖ ≤ K)
    (ha : ∀ i, Local.Ritz a (b.A u) t ε (testing ρ y) (testing R y) (p.p i y))
    (hb : ∀ i, Local.Ritz a (b.A v) t ε (testing ρ y) (testing R y) (p.p i y)) :
    |p.run b a t R u y - p.run b a t R v y| ≤ ε + 4*η*K^2/δ^2 := by
  have hs : testing ρ y ⊆ testing R y := Metric.closedBall_subset_closedBall hr
  apply score_stable
  intro i
  have h₁ := (ha i).compare ht hd hε ga
  have h₂ := (hb i).compare ht hd hε gb
  have h₃ := Local.monotone (testing ρ y) (p.p i y) ht hd ga hs
  have h₄ := Local.monotone (testing ρ y) (p.p i y) ht hd gb hs
  have h₅ := (h.read a (p.p i y) ht hd he ga gb).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hk i) 2) (by positivity)) (sq_nonneg _))
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁,h₄,(abs_sub_le_iff.mp h₅).1],
    by linarith only [h₂,h₃,(abs_sub_le_iff.mp h₅).2]⟩

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

theorem stable_of_compression (x : UnitTorus) (R : ℝ) {δ η ε K ρ : ℝ}
    (hd : 0 < δ) (he : 0 ≤ η) (hε : 0 ≤ ε)
    (hb : η ≤ 10*s.δ/4) (hc : ε + 4*η*K^2/δ^2 ≤ 1/2)
    (hr : ρ ≤ m.C*n*Real.sqrt (r.t (j+1)))
    (hg : ∀ u, Screen.Lower a (Screen.form ((m.startAt i r B c d a hn j j).A u))
      (r.t (j+1)) δ)
    (hk : ∀ y i, ‖(m.probes (Real.sqrt (r.t (j+1)))).p i y‖ ≤ K)
    (ht : ∀ u y, dist y x ≤ 2*Real.sqrt (r.t (j+1)) →
      ∀ l, Local.Ritz a ((m.startAt i r B c d a hn j j).A u) (r.t (j+1)) ε
        (testing ρ y) (testing (m.C*n*Real.sqrt (r.t (j+1))) y)
        ((m.probes (Real.sqrt (r.t (j+1)))).p l y))
    (hf : ∀ u v : Tape j, parts (testing R x) u = parts (testing R x) v →
      ∀ y, dist y x ≤ 2*Real.sqrt (r.t (j+1)) →
      FormError ((m.startAt i r B c d a hn j j).A u) ((m.startAt i r B c d a hn j j).A v)
        (r.t (j+1)) η (testing (max ρ (m.width.B*Real.sqrt (r.t (j+1)))) y)) :
    m.Stable i r B c d a hn j x R := by
  intro u v huv y hy
  have hm (r' : ℝ) (hr' : r' ≤ max ρ (m.width.B*Real.sqrt (r.t (j+1)))) :
      FormError ((m.startAt i r B c d a hn j j).A u) ((m.startAt i r B c d a hn j j).A v)
        (r.t (j+1)) η (testing r' y) := by
    intro f h
    exact hf u v huv y hy f
      (h.mono fun _ hz h₀ => hz (fun h₁ => h₀ (Metric.closedBall_subset_closedBall hr' h₁)))
  exact ⟨((hm ρ (le_max_left _ _)).score_compression (m.probes _) (m.startAt i r B c d a hn j j)
    (r.pos _) hd he hε hr (hg u) (hg v) (hk y) (ht u y hy) (ht v y hy)).trans hc,
    ((hm _ (le_max_right _ _)).rayleigh a (r.pos _) he (hg u) (hg v)).trans hb⟩

end Method
end Critical.Shield
