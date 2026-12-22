import PaperAlignment.FixedReference

/-! Local Lipschitz bounds for the clock and matrix at a common fixed reference. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



open Tangent
variable {v : Input} {Y E : ℝ}

def LocalReadings (g : Gauge W φ m B A) (N : ℝ) (w v : Input) (b : State) (E : ℝ) : Prop :=
  (NearLip (fun x => g.frozenClock N x b) w ∧ LocalRay (fun x => g.frozenClock N x b) w v E) ∧
  ∀ i j, NearLip (fun x => g.frozenMatrix N x b i j) w ∧
    LocalRay (fun x => g.frozenMatrix N x b i j) w v E

theorem patch_ray {H : Input → ℝ} (hd : ∀ᶠ u in offsets w,
    |H (u.1+u.2 • v)-H u.1| ≤ Y*|u.2|) : LocalRay H w v Y := by
  intro r hr
  have hh : ∀ᶠ u : Input × ℝ in 𝓝 (w,(0:ℝ)), |H (u.1+u.2 • v)-H u.1| ≤ r*|u.2| := by
    filter_upwards [eventually_nhdsWithin_iff.mp hd] with u hu
    by_cases h₀ : u.2 = 0
    · simp [h₀]
    exact (hu h₀).trans (mul_le_mul_of_nonneg_right hr.le (abs_nonneg _))
  rw [nhds_prod_eq] at hh
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp hh
  refine ⟨s,hs,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht,self_mem_nhdsWithin] with a ha hp
  intro z hz
  have hh : |H (z+a • v)-H z| ≤ r*|a| := hst (show (z,a) ∈ s ×ˢ t from ⟨hz,ha⟩)
  rw [abs_of_pos (show 0 < a from hp)] at hh
  rw [Real.dist_eq]
  exact hh

theorem FixedModes.patch (s : g.FixedModes N w x₀)
    (hn : 0 < N) (hg : matrixCube (g.frozenMatrix N w x₀) (1/64))
    (hl : 1/(8*N) ≤ g.frozenVar N w x₀)
    (hs : ∀ᶠ u in offsets w,
      (∀ i j, |g.frozenMatrix N (u.1+u.2 • v) x₀ i j - g.frozenMatrix N u.1 x₀ i j| ≤
        4*E*|u.2|) ∧ |g.frozenVar N (u.1+u.2 • v) x₀ - g.frozenVar N u.1 x₀| ≤ 3*E*|u.2|)
    (h₁ : 4*E ≤ Y) (h₂ : (36*(4*E)*(16*N)+2*(3*E)*(16*N)^2)/d₀ ≤ Y) :
    g.LocalReadings N w v x₀ Y := by
  have hp := lt_of_lt_of_le (by positivity : 0 < 1 / (8*N)) hl
  constructor
  · refine ⟨s.clock hp hg,patch_ray ?_⟩
    have hx : 1/(16*N) < g.frozenVar N w x₀ :=
      (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans_le hl
    have hv := s.variance.continuousAt.eventually (le_mem_nhds hx)
    have hG : ∀ᶠ z in 𝓝 w, matrixCube (g.frozenMatrix N z x₀) (1/32) := by
      unfold matrixCube
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      exact ((s.entry i j).continuousAt.sub continuousAt_const).abs.eventually
        (ge_mem_nhds ((hg i j).trans_lt (by norm_num)))
    have hh : ∀ᶠ z : Input × ℝ in 𝓝 (w,(0:ℝ)), 4*E*|z.2| ≤ 1/64 :=
      (continuous_const.mul continuous_snd.abs).continuousAt.eventually (ge_mem_nhds
        (show 4*E*|(0:ℝ)| < 1/64 by norm_num))
    filter_upwards [hs,offsets_base.eventually (hv.and hG),(offsets_move v).eventually hv,
      hh.filter_mono nhdsWithin_le_nhds] with u hu hbase hmov hdist
    refine (clock_lipschitz (Q:=g.frozenMatrix N (u.1+u.2 • v) x₀)
      hbase.2 hdist hu.1 (by positivity : 0 < 16*N) hmov hbase.1 hu.2).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
  intro i j
  exact ⟨s.entry i j,patch_ray (hs.mono fun _ h => (h.1 i j).trans
    (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)))⟩

end Gauge
end Critical.Shield.Method.Vary
