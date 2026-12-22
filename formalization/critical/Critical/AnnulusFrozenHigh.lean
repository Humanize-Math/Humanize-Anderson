import Critical.AnnulusFrozenBoard
import Critical.AnnulusBallTrial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenHighFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)

theorem frozen_inert (hv : forward (r₀) w.2.1.2.1 X = 0)
    (hk : k ≤ endIndex) (l : ℕ) (hl : l ≤ s.grid.k) :
    Even.Capped ν₀ 128 (d.frozenScaled hk X l) 0 := by
  let V (l : ℕ) := (Room.motionBudget s:ℝ)*‖(h₀).combined (coord (endLevel+1)) l‖
  let R := ∑ l ∈ Finset.range (s.grid.k+1), V l
  have hv' (l) : 0 ≤ V l := mul_nonneg (NNReal.coe_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
  have hr : 0 ≤ R := Finset.sum_nonneg fun _ _ => hv' _
  have hb (l) (hl : l ≤ s.grid.k) : V l ≤ R :=
    Finset.single_le_sum (f:=V) (fun _ _ => hv' _) (Finset.mem_range.mpr (Nat.lt_succ.mpr hl))
  have hz : d.JetCap X 0 := by
    intro l _
    rw [hv,zero_mul]
    simpa only [map_zero] using
      (Even.Bound.zero (μ:=ν₀) (p:=128) (H:=Op)).capped
  have hh (i : ℕ) (hi : i < k) (t : UnitTorus) :
      Even.Bound ν₀ (2*64) ((d.walk X k i).read t) (0 / (σ₀)) := by
    have hu := d.walk_128 X hz le_rfl hr hb (hi.le.trans hk) _
      (s.scheduled d.fit d.small (hi.le.trans hk)).bound
    have ha := d.row_reduce hk X hi hz hu t
    simp only [initialBill,hv,norm_zero,mul_zero,zero_mul,sub_zero,add_zero] at ha
    exact ha
  have hh' := d.frozen_high (by decide : (64:ℕ) ≠ 0) hk X hr le_rfl hb hh l hl
  rw [mul_zero] at hh'
  exact hh'

def FrozenHigh (d : Board s w N θ M) (X : TangentV) (p : ℕ) (H c : ℝ) : Prop :=
  ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (c*A)*H ∧
  (∀ l ≤ s.grid.k, Even.Capped ν₀ p (fun z => scaling w A (r₀) X •
      d.room.self_of_nhds.frozenJet (passing w A (r₀) X) s.surface l z) (Real.exp (c*A)*H)) ∧
  ∀ {k} (hk : k ≤ endIndex) (l : ℕ), l ≤ s.grid.k →
    Even.Capped ν₀ p (d.frozenScaled hk X l) (Real.exp (c*A)*H)

theorem frozen_high_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles)
    {p : ℕ} (hn : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {Y : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*Y →
        (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*Y) →
        d.FrozenHigh X (2*p) Y c := by
  obtain ⟨c,hc,he⟩ := frozen_jet_high (Nat.mul_pos (by decide : 0 < 2) hn) W φ m B hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and
    ((annularGain_large p).and (Room.coord_small (W:=W) (B:=B) φ m))
  let v := c+historyExponent m+52
  have hc' := historyExponent_nonneg m
  refine ⟨v,by unfold v;linarith only [hc,hc'],?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N ht hφ
  intro A θ M s w d hl hw X Y hf hs
  obtain ⟨hjet,hgain,hcoord⟩ := hT A (ht.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  have hy : 0 ≤ Y := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hm {b : ℝ} (hb : b ≤ v) : Real.exp (b*A)*Y ≤ Real.exp (v*A)*Y :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb s.pos.le)) hy
  refine ⟨hf.trans (hm (by unfold v;linarith only [hc,hc'])),?_,?_⟩
  · intro l hℓ
    let r := Tangent.Radii.radius N A θ 0
    let σ := scaling w A r X
    let u := passing w A r X
    have hσ : 0 < σ := Shot.factor_pos A r w.2.1.2.1 X
    have he : σ*‖u‖ = ‖forward r w.2.1.2.1 X‖ := by
      change σ*‖-σ⁻¹ • forward r w.2.1.2.1 X‖ = _
      rw [_root_.norm_smul (-σ⁻¹) _,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),
        ←mul_assoc,mul_inv_cancel₀ hσ.ne',one_mul]
    have h₁ := hjet d.room.self_of_nhds d.room hl hw u σ hσ.le l hℓ
    rw [he] at h₁
    exact h₁.mono ((mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans (by
      rw [←mul_assoc,←Real.exp_add,show c*A+13*A=(c+13)*A by ring]
      exact hm (by unfold v;linarith only [hc'])))
  intro k hk l hℓ
  by_cases hv : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · exact (inert_cap (d.frozen_inert hv hk l hℓ)).mono (by positivity)
  refine (d.frozen_ceiling hn.ne' hk X (hcoord _ heps _) hgain l hℓ).mono
    ((mul_le_mul_of_nonneg_left (hs hv) (Real.exp_pos _).le).trans ?_)
  rw [←mul_assoc,←Real.exp_add,show (historyExponent m+39)*A + 13*A =
        (historyExponent m+52)*A by ring]
  exact hm (by unfold v;linarith only [hc])

end Board
end Gauge
end Critical.Shield.Method.Vary
