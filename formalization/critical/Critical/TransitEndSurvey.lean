import Critical.TransitEndRaw

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndSurveyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {q : Seed.Plan β} (m : Method q.setup) {N L B c x : ℝ}
  (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))


variable {K : ℝ} {J p p' : ℕ}

def CountedEnd (c K : ℝ) (J p p' : ℕ) (z : Space Ω) : Prop :=
  m.Counted W φ i r hn hG c K J p z ∧
  m.packed W φ i r hn hG c (i.length^(packingPower (J+1) p'+1)) K z

def ReliableEnd (c K : ℝ) (J p p' : ℕ) : Prop :=
  (supply P).real {z | ¬m.CountedEnd W φ i r hn hG c K J p p' z} ≤ Real.exp (-m.badRate*N)/2

variable {W φ m i r hn hG} {scope : Course (Space Ω) m → Prop}

theorem ReliableEnd.typical (h : m.ReliableEnd W φ i r hn hG c K J p p') :
    m.Typical W φ i r hn hG c K J p := by
  refine (measureReal_mono ?_).trans h
  intro z hz hx
  exact hz hx.1

theorem SurveyBounds.end_counts (h : SurveyBounds W φ m L B scope (|m.badRate|+12))
    (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ (J p p' : ℕ) (K : ℝ), ∀ᶠ N in atTop,
      Rings.Wide q.setup J p K N ∧ Rings.EndWidth q.setup (J+1) p' K N ∧
        ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
          (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
        scope (physical W φ m L B N i c x hG hn r) → m.ReliableEnd W φ i r hn hG c K J p p' := by
  obtain ⟨κ,hκ,T,hs⟩ := h.small
  obtain ⟨U,hu⟩ := h.trust
  obtain ⟨d⟩ := h.family
  obtain ⟨J,_,hcloud⟩ := m.cloud_rare W φ d.profiles hl hb
    (by positivity : 0 ≤ |m.badRate|+2) hκ hκ
  obtain ⟨K,hK,hpack⟩ := m.packing_rare W φ d.profiles hl hb (|m.badRate|+2)
  obtain ⟨p,hwide⟩ := Rings.wide q.setup J hK.le
  obtain ⟨p',hend⟩ := Rings.end_widths q.setup (J+1) hK.le
  refine ⟨J,p,p',K,?_⟩
  filter_upwards [hwide,hend,hcloud p,hpack (packingPower J p+1),
    hpack (packingPower (J+1) p'+1),eventually_ge_atTop T,eventually_ge_atTop U,
    eventually_ge_atTop (3:ℝ)] with N hw he hc hp hp' hlo hu' hn
  refine ⟨hw,he,?_⟩
  intro i c x G hG h₀ r hg
  have hr := h.origin _ hg
  have hh : N ≤ i.length := hr.start.low
  have ht := hu _ hg (hu'.trans hh)
  have hi := hs N i c x hG h₀ r (hlo.trans hh) hg
  rw [show |m.badRate|+12 = |m.badRate|+2+10 by ring] at hi
  have hc' := hc (x := x) (c := c) hG h₀ r hr ht hi
  have hp₁ := hp (x := x) (c := c) hG h₀ r hr ht
  have hp₂ := hp' (x := x) (c := c) hG h₀ r hr ht
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hc' hp₁)) hp₂).trans ?_))
  · intro z hz
    rcases not_and_or.mp hz with h₁|h₂
    · exact Or.inl (not_and_or.mp h₁)
    exact Or.inr h₂
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ = 6 * Real.exp (-(|m.badRate|+2)*N) := by ring
    _ ≤ Real.exp (2*N) * Real.exp (-(|m.badRate|+2)*N) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (2*N),hn])
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self m.badRate)
        (by linarith only [hn] : 0 ≤ N)]

end Critical.Shield.Method

