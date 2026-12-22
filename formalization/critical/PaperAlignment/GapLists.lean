import PaperAlignment.GapModulus

/-! List-independent constants and their transfer to the physical white
noise and auxiliary field model. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method


theorem lists_locality (m₀ : Method s) (K : ℝ) (hb : 0 < b) :
    ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧ ∀ test : ℝ → Probes, let m := m₀.varied test
    ∀ {N n L B c : ℝ} (i : Cutoff) (r : Mesh s N (micro L B i))
      (d : Kinetic) {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < n),
      Fits s N n m.width.B → s.Good N n → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d →
      (∀ k < r.k, 2 * Real.pi * Real.sqrt (r.t (k+1)) ≤ 1) →
      (∀ k < r.k, m.Localized (Real.sqrt (r.t (k+1))) b K) →
      ∀ j < r.k, ∀ {U : ℝ} {x : UnitTorus} {u v : Tape j},
      matchOn j u v x (U*Real.sqrt (r.t (j+1))) →
      m.Decisions i r B c d (matrixHeat G hG) hn j u v x (C*Real.exp (-d₀*U)) := by
  obtain ⟨C,d₀,hC,hd₀,h⟩ := m₀.uniform_trials K hb
  obtain ⟨L,hL,hs⟩ := switch_exists
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  obtain ⟨p⟩ := Cascade.plan s m₀.width.B 0 (m₀.switchCost_pos hL) (fee_pos K (10*s.δ)) hC hd₀
  refine ⟨p.scalar (m₀.switchFee L),p.rate,p.scalar_pos _,p.rate_pos hd₀,?_⟩
  intro test m N n L' B c i r d G hG hn fit good hl hB hm hg hp hπ hprobes j hj U x u v hx
  have hh := h test i r d hG hn fit good hl hB hm hg hp hπ hprobes j hj
  exact hh.modulus hd hC hd₀ hL hs hj p hx

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)

variable (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

theorem flag_data (u : Space Ω) :
    m.flag i r B c d a hn j (m.data W φ i r j u) =
      (m.test r a n j (m.prior W r a hn (original W φ i B c d) j)).F u :=
  m.test_of_eq r a n j (m.same_start W φ i r B c d a hn j j le_rfl u)

theorem amount_data (u : Space Ω) :
    m.amount i r B c d a hn j j (m.data W φ i r j u) =
      ((m.rule W r a n).paint r hn (original W φ i B c d)).m j u := by
  let v := m.data W φ i r j u
  let p := m.startAt i r B c d a hn j j
  let b := m.prior W r a hn (original W φ i B c d) j
  have hh : (m.test r a n j p).F v = (m.test r a n j b).F u :=
    m.flag_data W φ i r B c d a hn j u
  unfold amount
  rw [Rule.equation,Rule.equation]
  ext z
  change ψ ((m.test r a n j p).smooth m.d _ v z + j₀ (jitter r j n j (m.data W φ i r j u) z)) =
    ψ ((m.test r a n j b).smooth m.d _ u z + j₀ (m.input W r n j u z))
  rw [m.jitter_data W φ i r j le_rfl,Choice.smooth,Choice.smooth]
  simp only [hh]

def PhysicalDecisions (D : ℝ) (u v : Space Ω) (x : UnitTorus) : Prop :=
  let b := original W φ i B c d
  let F := (m.test r a n j (m.prior W r a hn b j)).F
  let p := (m.rule W r a n).paint r hn b
  |F u x - F v x| ≤ D ∧ |p.m j u x - p.m j v x| ≤ D

variable {W φ i m r B c d a hn j} {u v : Space Ω} {x : UnitTorus} {R : ℝ}

theorem Decisions.physical
    (h : m.Decisions i r B c d a hn j (m.data W φ i r j u) (m.data W φ i r j v) x R) :
    m.PhysicalDecisions W φ i r B c d a hn j R u v x := by
  unfold Decisions at h
  rw [flag_data,flag_data,amount_data,amount_data] at h
  exact h

theorem data_match
    (h : ∀ z ∈ testing R x, (Resampling.field φ (Seed.copy W 0) i u z).re =
      (Resampling.field φ (Seed.copy W 0) i v z).re)
    (he : ∀ k ≤ j, ∀ z ∈ testing R x, m.auxValue W r k u z = m.auxValue W r k v z) :
    matchOn j (m.data W φ i r j u) (m.data W φ i r j v) x R := by
  rintro ⟨k,hk⟩ z hz
  cases k with
  | zero => exact h z hz
  | succ k => exact he k (by omega) z hz

end Method
end Critical.Shield
