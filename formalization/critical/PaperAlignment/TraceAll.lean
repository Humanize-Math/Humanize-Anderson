import PaperAlignment.TraceComplete
import PaperAlignment.TraceAverages
import Critical.SamplingEntry

/-! Proposition trtransfer. Select B after K. All points, meshes, Bernoulli
parameters, observation radii and dampings use the same threshold.
The only probabilistic input at the point is the cap on alarms. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 2400000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)

theorem paper_trtransfer {K L β : ℝ} (hk : 0 ≤ K) (hl : 0 ≤ L) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), m.ReadyBasis φ (L+1) B →
    ∀ᶠ N in atTop, ∀ p : Record.Point N L, matrixCube p.G (1/16) →
    let x := p.i.y*Real.sqrt p.G.det/N - 1
    let hG := matrixCube_of_upper p.symm p.cube
    |x| ≤ 2*β/1000 →
    Alarm.Numbers W φ m (L+1) B N p.i p.c x hG →
    ∀ r : Mesh q.setup N (micro (L+1) B p.i),
    let b := sample φ (Seed.copy W 0) B p.i p.c p.kinetic
    let a := matrixHeat p.G hG
    ∃ (h : Ready φ (Seed.copy W 0) q L B N p.i) (hp : Principal p.kinetic)
        (hx : |x| ≤ 2*β/1000),
      let hn := h.1.good.2.1.1
      let f := (m.rule W r a ⌊p.i.length⌋₊).paint r hn b
      ∃ z : EarlyTests (law P : Measure (Space Ω)) q p.i x b a r hn f,
      ∀ n ∈ Set.Icc N (2*N), EarlyTests.estimates φ (Seed.copy W 0) p q f r
        (z.physical h.1 h.2 hp (point_mass p.size.length p.mass) hx _
          (Seed.physical φ (Seed.copy W 0) p)) n K := by
  filter_upwards [precision_averages W φ hk,early_averages W φ,
    ready (β := β) φ (Seed.copy W 0) hl] with B ha hb hc
  intro q m basis
  obtain ⟨T,ht⟩ := hc q
  have hl' := add_nonneg hl zero_le_one
  filter_upwards [ha m hl' basis,hb m hl' basis,fits q.setup m.width.B,
    eventually_ge_atTop T] with N h₁ h₂ hf hT p hg x hG hx hcap r b a
  have hi := p.size.length.ge
  have hN : 0 ≤ N := p.size.length ▸ p.i.length_pos.le
  have hu : p.i.length ≤ 2*N := by linarith only [p.size.length,hN]
  have hs : Record.Corridor p.i.length p.i := p.size.length.symm ▸ p.size
  have hm := point_mass p.size.length p.mass
  have hp := recorded_principal p hg
  have h := ht N hT p.i hi hu p.size.strength
  have hw := h₂ p.i hi hu hs p.c hG hm hp
  have hz := m.earlier_tests W φ hcap hw (hf p.i hi) h.1.good.2.1.1 r
  refine ⟨h,hp,hx,hz,?_⟩
  intro n hn
  refine hz.trtransfer (p := p) h hp hx hn.1 ?_
  intro j hj t h' u
  obtain ⟨v⟩ := h₁ p.i hi hu hs p.c hG hm hp h.1.good.2.1.1 r j hj t h' u
  have H := mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ K+3 by linarith)
  exact ⟨{ v with total := v.total.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [H])) (sq_nonneg _)) }⟩

end Critical.Shield.Method
