import Critical.LocalUpperActual
import Critical.LocalUpperWeight

/-! Compact pulse lists, with both choices of normalization, meet the
source requirement uniformly on sufficiently small mesh radii. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

open scoped Topology
namespace Method
variable {β : ℝ} {s : Setup β} (m : Method s) {b : ℝ}

theorem localized_bank (a : Bank) (ha : m.probes = a.tests) (hb : 0 < b) :
    ∃ K : ℝ, ∀ᶠ w : ℝ in 𝓝[>] 0, m.Localized w b K := by
  let c (i : Fin a.m) :=
    (‖(a.list i).euclidean (a.list i).γ‖/2)⁻¹*(a.list i).tailConst b
  have hh : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ i : Fin a.m, ∀ y : UnitTorus,
      ‖Decay.weight (screeningDistanceWeight y w b) ((a.list i).probe w y)‖ ≤ c i :=
    eventually_all.mpr fun i => (a.list i).weighted_probe hb
  refine ⟨Finset.univ.sup' Finset.univ_nonempty c,?_⟩
  filter_upwards [hh] with w hw
  rw [Localized,ha]
  intro y i
  exact (hw i y).trans (Finset.le_sup' c (Finset.mem_univ _))

theorem localized_orbit {l : ℕ} [NeZero l] (P : Fin l → Pulse) (ha : m.probes = Pulse.probes P)
    (hb : 0 < b) : ∃ K : ℝ, ∀ᶠ w : ℝ in 𝓝[>] 0, m.Localized w b K := by
  let a := Pulse.orbit P
  let c (i : Fin (Pulse.size l)) := ‖(a i).euclidean (a i).γ‖⁻¹*(a i).tailConst b
  haveI : NeZero (Pulse.size l) := ⟨(Pulse.size_pos l).ne'⟩
  have hh : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ i : Fin (Pulse.size l), w*(a i).δ < 1/2 :=
    eventually_all.mpr fun i => Pulse.scale_small _
  have small : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  refine ⟨Finset.univ.sup' Finset.univ_nonempty c,?_⟩
  filter_upwards [self_mem_nhdsWithin,small,hh] with w hw h₁ hs
  rw [Localized,ha]
  intro y i
  exact ((a i).weighted_fixed hw h₁.le hb (hs i) y).trans (Finset.le_sup' c (Finset.mem_univ _))

theorem meshes {p : ℝ → Prop} (hp : ∀ᶠ w : ℝ in 𝓝[>] 0, p w) (s : Setup β) :
    ∀ᶠ N : ℝ in atTop, ∀ {τ : ℝ} (r : Mesh s N τ), ∀ k < r.k, p (Real.sqrt (r.t (k+1))) := by
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhdsWithin_iff.mp hp
  filter_upwards [eventually_ge_atTop (1/ε/β)] with N hN τ r k hk
  have hw := Real.sqrt_pos.mpr (r.pos (k+1))
  have hr : Real.sqrt (r.t (k+1)) ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hk
  have he : Real.exp (-β*N) < ε := by
    rw [neg_mul,Real.exp_neg,← one_div,div_lt_iff₀ (Real.exp_pos _),mul_comm]
    apply (div_lt_iff₀ hε).mp
    linarith only [(div_le_iff₀ s.beta).mp hN,Real.add_one_le_exp (β*N)]
  apply hh
  refine ⟨Metric.mem_ball.mpr ?_,hw⟩
  rw [dist_zero_right,Real.norm_of_nonneg hw.le]
  exact hr.trans_lt he

def Profiles : Prop := ∃ b K : ℝ, 0 < b ∧ ∀ᶠ w : ℝ in 𝓝[>] 0, m.Localized w b K

theorem bank_profiles (a : Bank) (ha : m.probes = a.tests) : m.Profiles := by
  obtain ⟨K,hK⟩ := m.localized_bank a ha zero_lt_one
  exact ⟨1,K,zero_lt_one,hK⟩

theorem orbit_profiles {l : ℕ} [NeZero l] (P : Fin l → Pulse) (ha : m.probes = Pulse.probes P) :
    m.Profiles := by
  obtain ⟨K,hK⟩ := m.localized_orbit P ha zero_lt_one
  exact ⟨1,K,zero_lt_one,hK⟩

end Method
end Critical.Shield
