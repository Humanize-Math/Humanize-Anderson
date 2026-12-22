import Critical.AnnulusFrozenHigh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenExponentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



/-- Dependence on the two decision parameters and on the mesh, with no
dependence on its localization multiplier or on the chosen mollifier. -/
def frozenExponent (q : Plan β) (h K : ℝ) :=
  let L := switch_exists.choose
  let δ := 10*q.setup.δ
  let R := (2*L)*(L/h)
  let gain := q.setup.M*(R*(2*(K^2/δ+1)*137))/δ
  let hist := q.setup.M*(2*L*((L/h+L/δ)*(17/δ*(2*h+1+6*δ))))*q.setup.loss.K
  gain*q.setup.loss.K+9+hist+52

theorem frozenExponent_eq (m : Method q.setup) (K : ℝ) :
    frozenExponent q m.H K = allGain m K*q.setup.loss.K+9+historyExponent m+52 := rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frozen_jet_explicit {p : ℕ} (hn : 0 < p)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hb : 0 < b)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      (a : s.Room w), (∀ᶠ u in 𝓝 w, s.Room u) → A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ v : Input, ∀ σ : ℝ, 0 ≤ σ → ∀ l ≤ s.grid.k, Even.Capped ν₀ p
        (fun z => σ • a.frozenJet v s.surface l z) (Real.exp ((allGain m K*q.setup.loss.K+9)*A)*(σ*‖v‖)) := by
  have hh := allGain_nn m K
  filter_upwards [Method.meshes hp q.setup,Room.weight_high hn W φ m B] with A hp he
  intro s w a ha hl hg v σ hσ l hℓ
  have hr : RateProbes s K := by
    intro i hi y j
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hp s.grid i hi y j)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have ha' := he a ha hl
  have hv : ‖Trajectory.Body.kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  have h₁ : ∀ᵐ z ∂ν₀, ‖σ • a.frozenJet v s.surface l z‖ ≤
      ((1+allGain m K)^s.grid.k*(σ*‖v‖)) * ‖a.firstWeight z‖ := by
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (a.firstWeight_nn z),_root_.norm_smul σ (a.frozenJet v s.surface l z),
      Real.norm_of_nonneg hσ]
    refine (mul_le_mul_of_nonneg_left (a.frozen_kinetic_jet hℓ z v hr _
      (a.frozen_jet_follows z v 0 l)) hσ).trans ?_
    have hu := add_le_add (mul_le_mul_of_nonneg_right hv s.reserve_pos.le)
      (le_refl ‖a.initialJet v s.surface z‖)
    have hm := s.reserve_pos
    exact (mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_right₀ (le_add_of_nonneg_right hh) hℓ) (hu.trans (a.initial_size hg v z))
      (add_nonneg (mul_nonneg (norm_nonneg _) hm.le) (norm_nonneg _)) (by positivity)) hσ).trans_eq
      (by ring)
  refine (ha'.capped.weighted (by positivity) h₁).mono ?_
  have h₂ : (1+allGain m K)^s.grid.k ≤ Real.exp (q.setup.loss.K*A*allGain m K) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) s.grid.k).trans ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right s.grid.count hh
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ σ*‖v‖)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm _ (σ*‖v‖),←Real.exp_add]
  ring_nf

theorem frozen_high_explicit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hb : 0 < b)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K)
    {p : ℕ} (hn : 0 < p) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {Y : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*Y →
        (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*Y) →
        d.FrozenHigh X (2*p) Y (frozenExponent q m.H K) := by
  let c := allGain m K*q.setup.loss.K+9
  have hc : 9 ≤ c := le_add_of_nonneg_left (mul_nonneg (allGain_nn m K) q.setup.loss.pos.le)
  have he := frozen_jet_explicit (Nat.mul_pos (by decide : 0 < 2) hn) W φ m B hb hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and
    ((annularGain_large p).and (Room.coord_small (W:=W) (B:=B) φ m))
  let v := c+historyExponent m+52
  have hc' := historyExponent_nonneg m
  rw [frozenExponent_eq]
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
