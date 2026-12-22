import Critical.SamplingLayers
import Critical.AlarmPrefix
import Critical.ScalarRisk

/-! The local averaging half of the two trials in §6 on the actual
product probability space. No activation estimate or uniform bound
on a derivative of the clipping function is required. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup)

def EarlierAverages (L B N : ℝ) (i : Cutoff) (c : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) :=
  ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
    let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
    let a := matrixHeat G hG
    let f := m.rule W r a ⌊i.length⌋₊
    ∀ j < r.k,
      let l := (f.flow r hn d).layer d j
      let z := ((f.paint r hn d).masks r).cell j
      Seed.Local (law P : Measure (Space Ω)) l z ((r.tiles j).region (q.R*N))
        (q.A N (r.t (j+1))) q.δ ((r.t (j+1))^2*Real.exp (-5*N))

theorem early_averages :
    ∀ᶠ B in atTop, ∀ {β L : ℝ} {q : Plan β} (m : Method q.setup), 0 ≤ L →
      m.ReadyBasis φ L B →
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      Record.Corridor i.length i →
      ∀ (c : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      |c-1| ≤ L/i.ε^2 → Principal (matrixKinetic G hG) →
      EarlierAverages W φ m L B N i c hG := by
  obtain ⟨B₀,h₀,T,hT⟩ := half_threshold W φ
  filter_upwards [eventually_ge_atTop B₀] with B hB
  intro β L q m hl basis
  have hb := h₀.trans_le hB
  filter_upwards [m.certificates W φ hl hb basis,m.margin_good W φ hl hb,m.good_five W φ hl hb,
    micro_cost hl hb q.setup.bound,eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with
    N h₁ h₀' h₂ h₃ h₄ h₅
  intro i hi hu hs c G hG hm hk hn r b a f j hj l z
  have hN := zero_lt_one.trans_le h₅
  exact h₂ i hi hu (h₃ i hu) hn r j hj c
    (matrixKinetic G hG) hG hm rfl hk (mul_pos q.spread hN) (q.A_pos h₅ (r.pos _)).le
    (h₀' i hi hu (hT B hB N h₄ i hi hs.strength) hn r j hj c (matrixKinetic G hG) _
      _ _ _ (h₁ i hi hu hs hn r j hj c hG hm hk))

theorem averages :
    ∀ᶠ B in atTop, ∀ {β L : ℝ} {q : Plan β} (m : Method q.setup), 0 ≤ L →
      m.ReadyBasis φ L B →
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      Record.Corridor i.length i →
      ∀ (c : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      |c-1| ≤ L/i.ε^2 → Principal (matrixKinetic G hG) →
      Alarm.LocalAverages W φ m L B N i c hG := by
  filter_upwards [early_averages W φ] with B h β L q m hl hq
  filter_upwards [h m hl hq,eventually_ge_atTop (0:ℝ)] with N h' hN
  intro i hi hu hs c G hG hm hk hn r b a f j hj l z t ht y
  obtain ⟨z⟩ := h' i hi hu hs c hG hm hk hn r j hj t ht y
  exact ⟨{ z with total := z.total.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hN])) (sq_nonneg _)) }⟩

end Critical.Shield.Method
