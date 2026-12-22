import Critical.TransitBoardRawFeedback

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardRawPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 870000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}


variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)


variable {X H : ℝ}
local notation "A₀" => scale (j+1)
local notation "t₀" => -(β/2) * A₀
local notation "cost₀" => naturalSize (j+1) w y
local notation "w₀" => levelInput j w y f t
local notation "v₀" => Prod.fst (Prod.snd (levelVelocity j w y f t))
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : g.Room (levelInput j w y f t)}

variable {C : ℝ}

open Tangent.Radii
open Tangent.Cylindrical.Local.Lattice


namespace FlatBoard

variable {κ : ℝ}

theorem raw_natural {V D U r : ℝ} (ha : 1 ≤ A) (hl : 1 ≤ L)
    (hu : 0 ≤ U) (hr : Real.exp (-2*A) ≤ r)
    (hv : |V| * r^2 ≤ 1601*(L*U)) (hd : D = A*(1601*(L*U))) :
    NaturalBudget A (3202*L) U V r D := by
  subst D
  have ha' := zero_lt_one.trans_le ha
  have hl' := zero_lt_one.trans_le hl
  have hw : A ≤ A^(3202*L) := Real.self_le_rpow_of_one_le ha (by linarith only [hl])
  refine ⟨hr,by positivity,?_⟩
  have h₀ : 0 ≤ U+r^2*|V|+A*(1601*(L*U)) := by positivity
  refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg h₀ (by norm_num)))
  have hh := le_mul_of_one_le_left (show 0 ≤ L*U by positivity) ha
  have hw' := mul_le_mul_of_nonneg_right hw (show 0 ≤ L*U by positivity)
  linarith only [hv,hh,hw']

theorem raw_point {θ S : ℝ}
    (p : FlatBoard (s:=g) (q:=q.half) (m:=m.half) h θ S)
    (ht : t ∈ Ioo (0:ℝ) 1) (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T (A₀)) (hm : D₀/(A₀) ≤ 1/128)
    (hfast : Batch.FastClose κ (j+1) w y)
    (ha : 1 ≤ (A₀)) (hlog : 100 ≤ Real.log (A₀)) (hL : 1 ≤ L)
    (hg : 0 < (w₀).2.1.2.1)
    (hprice : 8000000*(β/2) < 3*κ → ∀ {U v a D}, 0 ≤ U → U ≤ Real.exp (-(3*κ)*(A₀)) →
      NaturalBudget (A₀) (3202*L) U v a D →
      |v| ≤ Real.exp (8*(A₀)) ∧ D ≤ Real.exp (-(8000000*(β/2))*(A₀)))
    (htransport : RawTransport W φ m.half B (A₀))
    (hr : let r := Tangent.Radii.radius (A₀) (A₀) θ 0
          let Y := fixedColumn r (w₀).2.1.2.1 (v₀)
          let U := 1601*(L*(cost₀))
          g.TerminalControl (levelState j w y f t) (v₀) U ∧ |Y.2.1| ≤ U ∧
            (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ (A₀)*U)) :
    RawPoint g w y f t (4*1601*L) κ := by
  let r := Tangent.Radii.radius (A₀) (A₀) θ 0
  let Y := fixedColumn r (w₀).2.1.2.1 (v₀)
  let U := 1601*(L*(cost₀))
  obtain ⟨hc,hv,hD⟩ := hr
  have h₀ := scale_pos (j+1)
  obtain ⟨hu,hu'⟩ := naturalSize_bound (w:=w) (y:=y) ha
  have hL' := zero_lt_one.trans_le hL
  have hU : 0 ≤ U := by unfold U; positivity
  change |-(v₀).1*r^2| ≤ U at hv
  rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg r)] at hv
  refine ⟨hc.mono ?_,?_,?_⟩
  · change U ≤ _
    unfold U at *
    linarith only [hU]
  · change massWeight (A₀) * |(v₀).1| ≤ _
    refine (mul_le_mul_of_nonneg_right (massWeight_start p.grid.fit) (abs_nonneg _)).trans ?_
    change 4*r^2*|(v₀).1| ≤ _
    unfold U at hv
    linarith only [hv]
  intro hκ' hκ
  have hlow : Real.exp (-2*(A₀)) ≤ r := by
    rw [← Real.le_log_iff_exp_le (p.grid.fit.pos (Nat.zero_le _))]
    exact le_trans (by linarith only [h₀]) (Room.duo_start p.grid.fit hlog)
  obtain ⟨hle,hd⟩ := hprice hκ' hu (hu'.trans hfast)
    (raw_natural ha hL hu hlow hv rfl)
  have he := level_velocity_size (f:=f) e d (by linarith only [q.short]) hm ht hκ hfast hle
  refine ⟨he,?_⟩
  intro z hz q hw
  have hit : ∃ i ≤ p.grid.part.count, p.grid.atTime i = z := by
    rcases hz with h₁|h₂
    · exact p.grid.hits z (.inl h₁)
    rcases stationary_time h₂ with h₁|h₂
    · exact p.grid.hits z (.inr h₁)
    exact ⟨_,le_rfl,p.grid.last.trans h₂.symm⟩
  obtain ⟨i,hi,hy⟩ := hit
  subst z
  exact htransport p (v₀) i hg he ((hD i hi).trans hd)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
