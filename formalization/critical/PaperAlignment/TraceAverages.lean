import Critical.SamplingAverages
import PaperAlignment.TraceFunding

/-! Any fixed exponential rate simultaneously for all the resampled cells. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Filter Topology Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem threshold_for {D : ℝ} (hd : 0 < D) : ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ N₀ : ℝ, ∀ B ≥ B₀, ∀ N ≥ N₀, ∀ i : Cutoff,
    N ≤ i.length → i.strength ≤ 2*Real.pi →
    (normalProduct P : Measure (Ω × ℝ)).real (changed φ W B i) ≤ Real.exp (-D*N) := by
  obtain ⟨B₀,h₀,N₀,h⟩ := rare φ W hd
  refine ⟨B₀,h₀,N₀,?_⟩
  intro B hB N hN i hi hs
  have hc : changed φ W B i ⊆ changed φ W B₀ i := by
    intro x hx hxe
    apply hx
    refine (clampedPotential_eq_iff (h₀.le.trans hB) _).mpr ?_
    intro z
    exact ((clampedPotential_eq_iff h₀.le _).mp hxe z).trans
      (div_le_div_of_nonneg_right hB (sq_nonneg _))
  exact (measureReal_mono hc).trans ((h i (hN.trans hi) hs).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr hd.le))))

end Critical.Seed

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

def DeepAverages (K : ℝ) (L B N : ℝ) (i : Cutoff) (c : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) :=
  ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
    let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
    let a := matrixHeat G hG
    let f := m.rule W r a ⌊i.length⌋₊
    ∀ j < r.k,
      let l := (f.flow r hn d).layer d j
      let z := ((f.paint r hn d).masks r).cell j
      Seed.Local (law P : Measure (Space Ω)) l z ((r.tiles j).region (q.R*N))
        (q.A N (r.t (j+1))) q.δ ((r.t (j+1))^2*Real.exp (-(2*K+6)*N))

theorem precision_averages {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ B in atTop, ∀ {β L : ℝ} {q : Plan β} (m : Method q.setup), 0 ≤ L →
      m.ReadyBasis φ L B →
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      Record.Corridor i.length i →
      ∀ (c : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      |c-1| ≤ L/i.ε^2 → Principal (matrixKinetic G hG) →
      DeepAverages W φ m K L B N i c hG := by
  have hd : 100 ≤ 2*K+101 := by linarith
  obtain ⟨b,hb,T,ht⟩ := Seed.threshold_for φ W (show 0 < 2*K+101+1 by linarith)
  have h₀ : 0 < 2*b := by positivity
  filter_upwards [eventually_ge_atTop (2*b)] with B hB
  intro β L q m hl basis
  have hb := h₀.trans_le hB
  filter_upwards [m.deep_certificates W φ hd hl hb basis,m.deep_funded W φ (2*K+101) hl hb,
    m.funded_local W φ K hl hb,
    micro_cost hl hb q.setup.bound,eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with
    N h₁ h₀' h₂ h₃ h₄ h₅
  intro i hi hu hs c G hG hm hk hn r b a f j hj l z
  have hN := zero_lt_one.trans_le h₅
  exact h₂ i hi hu (h₃ i hu) hn r j hj c
    (matrixKinetic G hG) hG hm rfl hk (mul_pos q.spread hN) (q.A_pos h₅ (r.pos _)).le
    (h₀' i hi hu (ht (B/2) (by linarith only [hB]) N h₄ i hi hs.strength) hn r j hj c (matrixKinetic G hG) _
      _ _ _ (h₁ i hi hu hs hn r j hj c hG hm hk))

end Critical.Shield.Method
