import Critical.LocalUpperPhysical
import Critical.LocalUpperCascade
import Critical.DecayRitzUniform

/-! Fixed multiples of the observation radius suffice for the sandwich
and pair estimate. The inputs are conjugation bounds for the screening
kernel and exponential localization of the chosen probes. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method

variable {β : ℝ} {s : Setup β} {K D α b : ℝ}

theorem weight_lower {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (hb : 0 < b)
    (y : UnitTorus) (p : UnitTorusL2) :
    ‖p‖ ≤ ‖Decay.weight (screeningDistanceWeight y w b) p‖ := by
  let ψ := screeningDistanceWeight y w b
  rw [← one_mul ‖Decay.weight ψ p‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight ψ) p] with x hx
  rw [Decay.weight,hx,norm_mul,one_mul]
  change ‖p x‖ ≤ ‖(Real.exp (ψ x):ℂ)‖ * ‖p x‖
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr
    (le_trans (by positivity) (screeningDistanceWeight_bounds y x hw h₁ hb.le).1))

def Localized (m : Method s) (w b K : ℝ) : Prop :=
  ∀ y i, ‖Decay.weight (screeningDistanceWeight y w b) ((m.probes w).p i y)‖ ≤ K

theorem physical_stability (m : Method s) (K : ℝ) (hα : 0 < α) (hb : 0 < b) (D : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ {N n L B c : ℝ} (i : Cutoff) (r : Mesh s N (micro L B i))
      (d : Kinetic) {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < n),
      Fits s N n m.width.B → s.Good N n → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d →
      (∀ k < r.k, ∀ f, Allowed s (matrixHeat G hG) f → Decay.KernelCost f (Real.sqrt (r.t (k+1))) α D) →
      (∀ k < r.k, m.Localized (Real.sqrt (r.t (k+1))) b K) →
      ∀ j < r.k, ∀ x : UnitTorus,
      m.Stable i r B c d (matrixHeat G hG) hn j x (U*Real.sqrt (r.t (j+1))) := by
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have hD : 0 ≤ max heatCost D :=
    (show 0 ≤ heatCost by unfold heatCost; positivity).trans (le_max_left _ _)
  obtain ⟨C,d₀,hC,hd₀,hcomp⟩ := Decay.ritz_uniform hd hD hb hα K
  obtain ⟨U,hU,hs⟩ := m.uniform_stability K hd hC hd₀
  refine ⟨U,hU,?_⟩
  intro N n L B c i r d G hG hn fit good hl hB hm hg hp hcost hprobes j hj
  let a := matrixHeat G hG
  have gap (k : ℕ) (hk : k ≤ j) (u : Tape j) :
      Screen.Lower a (Screen.form ((m.startAt i r B c d a hn j k).A u))
        (r.t (k+1)) (10*s.δ) :=
    m.replay_gap i r B c d hn j hG fit hg hp good u (base_clipped i B c d j hl hB hm u)
      k (hk.trans_lt hj)
  have short (k : ℕ) (hk : k ≤ j) : Real.sqrt (r.t (k+1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using r.unit _ (hk.trans_lt hj)⟩
  apply hs i r B c d a hn j hj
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
