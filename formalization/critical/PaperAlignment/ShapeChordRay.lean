import PaperAlignment.ShapeChordSpan

/-! Any given velocity admits a sequence of nonzero real increments
along which the physical input stays in the room and the shape
parameter stays in the closed interval, even at the endpoints. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

theorem endpoint_direction (r : Shape) (l : ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ r.val + c*l ∈ Shape := by
  by_cases hl : l = 0
  · exact ⟨1,one_ne_zero,by simpa only [hl,mul_zero,add_zero] using r.property⟩
  have he : ∃ t : ℝ, t ∈ Shape ∧ t ≠ r.val := by
    by_cases h : r.val = 0
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp [h]⟩
    exact ⟨0,⟨le_rfl,zero_le_one⟩,Ne.symm h⟩
  obtain ⟨t,h₁,h₂⟩ := he
  refine ⟨(t-r.val)/l,div_ne_zero (sub_ne_zero.mpr h₂) hl,?_⟩
  rwa [div_mul_cancel₀ _ hl,show r.val+(t-r.val)=t by ring]

include hw in
theorem angular_ray (v : Input) (l : ℝ) :
    ∃ (θ : ℕ → ℝ) (rₐ : ℕ → Shape),
      (∀ n, θ n ≠ 0) ∧ Tendsto θ atTop (𝓝 0) ∧
      (∀ n, (rₐ n).val = r₀.val + θ n*l) ∧
      (∀ n, (F.pinned (rₐ n)).Room (w + θ n • v)) := by
  obtain ⟨c,hc,hl⟩ := endpoint_direction r₀ l
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let t := fun n => d n*c
  have ht : Tendsto t atTop (𝓝 0) := by simpa only [zero_mul] using hd.mul_const c
  have hr (n) : r₀.val + t n*l ∈ Shape := by
    have hu : d n ∈ Icc (0:ℝ) 1 := ⟨by unfold d; positivity,by
      unfold d
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)⟩
    have he := (convex_Icc (0:ℝ) 1) r₀.property hl (sub_nonneg.mpr hu.2) hu.1
      (sub_add_cancel 1 (d n))
    rw [smul_eq_mul,smul_eq_mul] at he
    rwa [show r₀.val+t n*l = (1-d n)*r₀.val + d n*(r₀.val+c*l) by unfold t; ring]
  have hx : Tendsto (fun n => w + t n • v) atTop (𝓝 w) := by
    simpa only [zero_smul,add_zero] using
      (tendsto_const_nhds (x:=w)).add (ht.smul (tendsto_const_nhds (x:=v)))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hx.eventually hw)
  refine ⟨fun n => t (n+k),fun n => ⟨_,hr (n+k)⟩,fun n => mul_ne_zero (by unfold d; positivity) hc,
    ht.comp (tendsto_add_atTop_nat k),fun _ => rfl,?_⟩
  intro n
  have hh := hk (n+k) (Nat.le_add_left k _)
  exact ⟨hh.lo,hh.hi,hh.inside,hh.principal,hh.clip⟩

end ShapeGauges
end Critical.Shield.Method.Vary
end