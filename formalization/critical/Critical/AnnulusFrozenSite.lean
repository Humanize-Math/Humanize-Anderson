import Critical.AnnulusFrozenRawAverage

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenSiteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenSiteSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenSiteBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
    {n : ℕ} {Γ I : Type} [MeasurableSpace Γ] {A K δ ε : ℝ} {F : Tape → ℝ}


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem average_bound (U : Reveal) (h : Bound (tapeLaw W) p F a) (hp : p ≠ 0) :
    Bound (tapeLaw W) p (U.average W (fluctuation W F)) (2*a) := by
  have hh := h.sub (Bound.constant (h.mean hp)) hp
  rw [two_mul]
  exact (hh.lift _ (U.refresh W).law).avg hp

theorem window_region {l : ℕ} (x : UnitTorus) {R : ℝ} (h : R ≤ ρ) (j : ℕ) :
    (Reveal.ofWindow (Cylindrical.Local.tube n l x R)).region j ⊆ Metric.closedBall x ρ := by
  simp only [Reveal.ofWindow,Cylindrical.Local.tube]
  split_ifs
  · exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall h)
  · exact empty_subset _
  · exact empty_subset _

def Cell (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {j : Fin (n+1) → Channel} (v : Raw.Readings j Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (i : I) (t : Γ) (ρ a b r : ℝ) :=
  let e := d.stencil n
  let L := Raw.localField W j (e.region i t)
  ∃ Y : Tape → ℝ, RawMajor W ρ 128 Y (2*a) (2*b) (2*r) ∧
    ∀ᵐ z ∂ν₀, Y (project W z) = v.F W e i t (L z)

theorem small_cell (j : Fin (n+1) → Channel) (v : Raw.Scan Ω Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (i : I) (t : Γ)
    (hw : d.radius i ≤ ρ)
    (h₁ : Bound ν₀ 128 (v.G i t) a) (h₂ : Bound ν₀ 256 (v.G i t) b)
    (hr : 0 ≤ r) : Cell W (v.readings W j) d i t ρ a b r := by
  let G := (v.readings W j).G i t
  let u := Raw.Scan.rebuild W j
  obtain ⟨e⟩ := realize (Raw.full_test W j)
  let U := Reveal.ofWindow (Cylindrical.Local.tube n (d.level i) (d.center i t) (d.radius i))
  have hg : Measurable G := ((v.readings W j).measured i).comp measurable_prodMk_left
  have hG : Bound (tapeLaw W) 128 (G ∘ e.read) a :=
    Allowance.restore_bound u e (by decide) h₁
  have hG' : Bound (tapeLaw W) 256 (G ∘ e.read) b :=
    Allowance.restore_bound u e (by decide) h₂
  let Y := U.average W (fluctuation W (G ∘ e.read))
  have hy : Measurable Y := U.average_meas W ((hg.comp e.meas).sub measurable_const)
  have hl : Localized (Metric.closedBall (d.center i t) ρ) Y :=
    U.local_average (window_region (d.center i t) hw)
  refine ⟨Y,RawMajor.single hy hy hl (average_bound U hG (by decide))
    (average_bound U hG' (by decide)) ?_,?_⟩
  · simp only [sub_self]
    exact Bound.zero.mono (by positivity)
  exact e.row U (e.local_field (Cylindrical.Local.tube_open n (d.level i)
    (d.center i t) (d.width i))) hg (hG.integral (by decide))

end Pieces
end Critical.Tangent.Even
