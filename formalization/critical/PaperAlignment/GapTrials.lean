import Critical.AlarmRegion
import Critical.ScoreUniform
import Critical.LocalMaskField

/-! Estimates for a single mesh, uniform in every collection of probes
with the same exponentially weighted bound. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method

variable {β : ℝ} {s : Setup β} {K D α b : ℝ}

/-- All parameters other than the measurements are held fixed. -/
def varied (m : Method s) (test : ℝ → Probes) : Method s :=
  { m with probes := test }

theorem uniform_trials (m₀ : Method s) (K : ℝ) (hb : 0 < b) :
    ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧ ∀ test : ℝ → Probes, let m := m₀.varied test
    ∀ {N n L B c : ℝ} (i : Cutoff) (r : Mesh s N (micro L B i))
      (d : Kinetic) {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < n),
      Fits s N n m.width.B → s.Good N n → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d →
      (∀ k < r.k, 2 * Real.pi * Real.sqrt (r.t (k+1)) ≤ 1) →
      (∀ k < r.k, m.Localized (Real.sqrt (r.t (k+1))) b K) →
      ∀ j < r.k, m.Trials i r B c d (matrixHeat G hG) hn j (10*s.δ) K C d₀ := by
  obtain ⟨α,D,hα,_,hc⟩ := Decay.matrix_cost
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have hD : 0 ≤ max heatCost D :=
    (show 0 ≤ heatCost by unfold heatCost; positivity).trans (le_max_left _ _)
  obtain ⟨C,d₀,hC,hd₀,hcomp⟩ := Decay.ritz_uniform hd hD hb hα K
  refine ⟨C,d₀,hC,hd₀,?_⟩
  intro test m N n L B c i r d G hG hn fit good hl hB hm hg hp hπ hprobes j hj
  have hcost (k : ℕ) (hk : k < r.k) (f : RealAxis.HeatSymbol) (hf : Allowed s (matrixHeat G hG) f) :
      Decay.KernelCost f (Real.sqrt (r.t (k+1))) α D := by
    obtain ⟨H,hH,hh⟩ := hf.matrix (G := G) (hG := hG)
    rw [hh]
    intro ψ κ hψ hκ
    exact hc hH (Real.sqrt_pos.mpr (r.pos _))
      (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using r.unit _ hk⟩) (hπ k hk) hψ hκ
  let a := matrixHeat G hG
  have gap (k : ℕ) (hk : k ≤ j) (u : Tape j) :
      Screen.Lower a (Screen.form ((m.startAt i r B c d a hn j k).A u))
        (r.t (k+1)) (10*s.δ) :=
    m.replay_gap i r B c d hn j hG fit hg hp good u (base_clipped i B c d j hl hB hm u)
      k (hk.trans_lt hj)
  have short (k : ℕ) (hk : k ≤ j) : Real.sqrt (r.t (k+1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using r.unit _ (hk.trans_lt hj)⟩
  refine ⟨gap,?_,?_⟩
  · intro k hk y l
    exact (weight_lower (Real.sqrt_pos.mpr (r.pos _)) (short k hk) hb y _).trans
      (hprobes k (hk.trans_lt hj) y l)
  · intro k hk u y R t w H l f hf
    let z := m.startAt i r B c d a hn j k
    have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
    have ht : w^2 = r.t (k+1) := Real.sq_sqrt (r.pos _).le
    have hz : z.ref.D = (matrixKinetic G hG).D :=
      (congrArg Kinetic.D (m.base_ref i r B c d a hn j k)).trans hg
    have hv : Decay.Prepared (z.V u) w (max heatCost D) :=
      Decay.Prepared.mono (m.replay_cost i r B c d a hn j fit good k (hk.trans_lt hj) u)
        (le_max_left _ D)
    have hc : Decay.KernelCost f w α (max heatCost D) := by
      intro ψ κ hψ hκ
      exact (hcost k (hk.trans_lt hj) f hf hψ hκ).mono
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
    have hg' : Screen.Lower f (Screen.form (z.A u)) (w^2) (10*s.δ) := by
      rw [ht]
      exact hf.above.lower (r.pos _) (gap k hk u)
    have h := hcomp hw (short k hk) z u hG hz hv f hc hg' y
      ((m.probes w).p l y) (hprobes k (hk.trans_lt hj) y l) R H
    rw [ht] at h
    exact h

end Method
end Critical.Shield
