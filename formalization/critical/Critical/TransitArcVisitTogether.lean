import Critical.TransitArcVisitCenter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVisitTogetherInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent

open Lens.FixedTrack



namespace VisitProbe

def test (d : s.VisitProbe) (v : Input) : Option (Grid 4) → Input × ℝ → (ℕ → Ω) → ℝ
  | none => d.mixed v
  | some k => d.slope v k

theorem test_meas (d : s.VisitProbe) (v : Input) (k : Option (Grid 4)) (x : Input × ℝ) :
    AEStronglyMeasurable (d.test v k x) ν₀ := by
  cases k with
  | none => exact d.mixed_meas v _
  | some k => exact d.slope_meas v k _

theorem subsequence (l : ℕ → s.VisitProbe) :
    ∃ (j : ℕ) (y : ℝ) (σ : ℕ → ℕ), j ≤ s.grid.k ∧ y ∈ s.grid.arc j ∧
      Tendsto σ atTop atTop ∧ Tendsto (fun n => (l (σ n)).y) atTop (𝓝 y) ∧
      ∀ n, (l (σ n)).index = j := by
  let stages (n : ℕ) : Fin (s.grid.k+1) := ⟨(l n).index,Nat.lt_succ_of_le (l n).p.bound⟩
  obtain ⟨j,ρ,hρ,hh⟩ := CompactSpace.tendsto_subseq stages
  have he : ∀ᶠ n in atTop, stages (ρ n) = j :=
    hh.eventually (show ∀ᶠ i in 𝓝 j, i = j by simp [nhds_discrete])
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  let t (n : ℕ) := ρ (n+m)
  have ht : Tendsto t atTop atTop := hρ.tendsto_atTop.comp (tendsto_add_atTop_nat m)
  have hi (n : ℕ) : (l (t n)).index = j.val :=
    congrArg Fin.val (hm _ (Nat.le_add_left _ _))
  have hw (n : ℕ) : (l (t n)).y ∈ s.grid.arc j.val := by
    rw [← hi n]
    exact (l (t n)).p.arc
  obtain ⟨y,hy,θ,hθ,hz⟩ := isCompact_Icc.tendsto_subseq hw
  exact ⟨j.val,y,t ∘ θ,Nat.le_of_lt_succ j.isLt,hy,ht.comp hθ.tendsto_atTop,hz,fun n => hi _⟩

theorem test_common {l : ℕ → s.VisitProbe}
    (ht₀ : Tendsto (fun n => (l n).y) atTop (𝓝 y))
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (hi : ∀ n, (l n).index = j)
    {E : Set (ℕ → Ω)} {D : (ℕ → Ω) → Operator}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hd : s.Differential j w v E D) (k : Option (Grid 4)) :
    ∃ F : (ℕ → Ω) → ℝ, ∀ (a : ℕ → Input × ℝ), Tendsto a atTop (offsets w) →
      ∀ᵐ z ∂(ν₀).restrict E, Tendsto (fun n => (l n).test v k (a n) z) atTop (𝓝 (F z)) := by
  let p := fun k z => prediction y k (Lens.triple (hw.self_of_nhds.contact hj hy) z)
          (hw.self_of_nhds.trend (-y) v (D z))
  cases k with
  | some k => exact ⟨p k,fun a ha => slope_limit ht₀ hj hy hi hw hd k a ha⟩
  | none =>
    let F := fun z => visitRead 0 (Lens.triple (hw.self_of_nhds.contact hj hy) z,visitSettings 0 y)
    refine ⟨fun z => (F z - ∫ u, F u ∂ν₀) * p 0 z,?_⟩
    intro a ha
    filter_upwards [ae_restrict_of_ae (moving_center ht₀ hj hy hi hw (offsets_base.comp ha)),
      slope_limit ht₀ hj hy hi hw hd 0 a ha] with z h₁ h₂
    exact h₁.mul h₂

theorem together {I : Type*} (p : I → s.VisitProbe) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (v : Input) (k : Option (Grid 4)) {Y L : ℝ}
    (hbad : ∀ i, (ν₀).real (hw.self_of_nhds.safe (p i).index)ᶜ ≤ Real.exp (-(Y+2)*L)) :
    Truncation.Together ν₀ (fun i => (p i).test v k) w L Y := by
  intro l a b ha hb
  obtain ⟨j,y,σ,hj,hy,hσ,ht,hi⟩ := subsequence (p ∘ l)
  let r := p ∘ l ∘ σ
  have hm := hw.self_of_nhds.safe_meas hj
  have hd := path_differential v hw s.surface_coupled hj
    ((ae_restrict_mem hm).mono fun _ hz => hw.self_of_nhds.safe_good hz)
  have he := hbad (l (σ 0))
  rw [show (p (l (σ 0))).index = j from hi 0] at he
  have hx : (ν₀).real (hw.self_of_nhds.safe j)ᶜ * Real.exp ((Y+1)*L) ≤
      Real.exp (-L) := by
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hf := Truncation.uniform_cut hm (Real.exp_pos _) (Real.exp_pos _) hx
    (a:=fun n => (r n).test v k (a (σ n))) (b:=fun n => (r n).test v k (b (σ n)))
    (fun n => (r n).test_meas v k _) (fun n => (r n).test_meas v k _)
  obtain ⟨F,hF⟩ := test_common (l:=r) ht hj hy hi hw hd k
  have hh := hf (by
    filter_upwards [hF _ (ha.comp hσ),hF _ (hb.comp hσ)] with z hz hz'
    simpa only [Function.comp_apply,sub_self] using hz.sub hz')
  obtain ⟨n,hn⟩ := hh.exists
  exact ⟨σ n,hn⟩

end VisitProbe
end Gauge
end Critical.Shield.Method.Vary
