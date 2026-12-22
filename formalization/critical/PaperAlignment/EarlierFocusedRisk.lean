import Critical.TransitBoardJumpSafety
import Critical.SpatialRestartSignal
import Critical.AnnulusFreePermitted
import PaperAlignment.EarlierFocusedSpace
import PaperAlignment.EarlierFocusedPenalty

/-! Consume the terminal filter, the history and the activation exclusions at the 256th-moment rate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedRiskUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

theorem jump_full_exclusion (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : Screens W φ m 2 B (restartPrice m K + 13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A}
      {w : Input} (h : s.Room w), -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      Through (s.sample w.2.1) P (-β*A) R → h.Exclusion s.grid.k (restartPrice m K) := by
  obtain ⟨l,hl,hr⟩ := ((uniform_closed W φ m 2 (by norm_num) d hb hT).and
    (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT)).exists
  filter_upwards [hr] with R hr
  filter_upwards [hr] with J hr
  obtain ⟨e,he,_⟩ := hl J
  filter_upwards [hr,hp J (rateAt l) e he] with A hu hp' s w h hw hs hc
  subst A
  let a := s.sample w.2.1
  have ha : a.i.length = -w.1 := s.at_length _
  have hw := hu a ha (s.valid hs)
  have heq : s.grid.k = a.r.k := (s.mesh_indices w.2.1).1
  have ht : s.grid.t = a.r.t := (s.mesh_indices w.2.1).2
  have hx : Face a (-β*(-w.1)) a.r.k := by
    refine ⟨le_rfl,?_⟩
    rw [← show a.r.logPoint a.r.k = -β*(-w.1) from final_radius a]
    exact a.r.arc_left _
  have hcap := (hc.near (by linarith only [hw.large]) hw.gap hx).1
  have hpr := hw.reliable.2 _ hx.bound hcap
  intro j hj i
  have hk : j < a.r.k := hj.trans_eq heq
  have ho : ObservedRecord W φ q m 2 B J (rateAt l) a j :=
    ⟨s.valid hs,fun l hl => hpr _ (hl.trans hk),fun l hl => hcap l (hl.trans_le hk)⟩
  obtain ⟨r,h₁,h₂,hr⟩ := h.included (v:=s) le_rfl rfl
    (fun t _ => congrFun ht t) hk ho i
  change r.p = a at h₁
  have hv : r.p.i.length = -w.1 := by rw [h₁,ha]
  refine (measureReal_mono hr).trans ((hp' r hv.ge (by rwa [h₁,h₂])).trans ?_)
  rw [hv,neg_mul]

theorem jump_reserve_history (family : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) (hc : RestartCover W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A}
      {x : State} (d : Board s (-A,x,0) N θ M),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      d.FilteredAtEnd → ∀ {y : ℝ} (e : s.Shot y) {D₁ D₂ : Set (ℕ → Ω)},
      (ν₀).real D₁ ≤ 2*Real.exp (-(256*(historyExponent m+62))*A) →
      (ν₀).real D₂ ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) →
      (ν₀).real (d.jumpAllowed y D₁ D₂)ᶜ ≤ Real.exp (-256*((historyExponent m+60)*A)) := by
  obtain ⟨T,ht⟩ := hc.1
  have ht' : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht'.eventually (jump_full_exclusion family hh hb hδ hu hT hc.2)] with R he
  filter_upwards [ht'.eventually he] with J he
  obtain ⟨T₀,he⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop T,
    eventually_ge_atTop |q.setup.loss.K|,eventually_ge_atTop (1:ℝ)] with N h₁ h₂ h₃ h₄
  intro A θ M s x d hx hrun hfilter y e D₁ D₂ hD₁ hD₂
  let h := d.room.self_of_nhds
  have hp := he A (h₁.trans d.fit.low) h (neg_neg A) hx hrun
  have hlen : h.data.i.length = A := (record_length h.pos x).trans (neg_neg A)
  have hclip := ht h.data.i ((h₂.trans d.fit.low).trans_eq hlen.symm) h.data.size.strength
  rw [hlen,show restartPrice m K+2+1 = restartPrice m K+3 by ring] at hclip
  have hs := h.safe_price le_rfl (h₃.trans d.fit.low) hclip hp
  let ε := Real.exp (-256*((historyExponent m+62)*A))
  have hs' : (ν₀).real (h.safe s.grid.k)ᶜ ≤ ε := by
    refine hs.trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right (restartPrice_lower m K) s.pos.le,s.pos]
  obtain ⟨T,hT',hT₀⟩ := hfilter
  have h₀' : (ν₀).real Tᶜ ≤ ε := hT₀.trans (Real.exp_le_exp.mpr (by linarith only [s.pos]))
  have h₅ : (ν₀).real D₁ ≤ 2*ε := by
    unfold ε
    rwa [show -256*((historyExponent m+62)*A) = -(256*(historyExponent m+62))*A by ring]
  have h₆ : (ν₀).real D₂ ≤ 3*ε := by
    have hc₀ : 256*(frozenExponent q m.H K+12) ≤ (plateDepth (frozenExponent q m.H K)).val :=
      le_max_right _ _
    have hc₁ : 256*(historyExponent m+62) ≤ 5*(plateDepth (frozenExponent q m.H K)).val := by
      linarith only [hc₀,frozenExponent_history m K,historyExponent_nonneg m]
    exact hD₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hc₁ s.pos.le])) (by norm_num))
  have hsub : (d.jumpAllowed y D₁ D₂)ᶜ ⊆ (h.safe s.grid.k)ᶜ ∪ Tᶜ ∪ D₁ ∪ D₂ := by
    intro z hz
    by_contra h₇
    simp only [Set.mem_union,Set.mem_compl_iff,not_or,not_not] at h₇
    obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := h₇
    have hg : z ∈ d.good := by
      rw [hT']
      exact ⟨Shot.later_safe h (s.scheduled d.fit d.small le_rfl).bound ha,hb⟩
    exact hz ⟨Shot.later_safe h e.bound ha,⟨hg,hc⟩,hd⟩
  have hbound := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hs' h₀')) h₅)) h₆))
  have hA := h₄.trans d.fit.low
  refine hbound.trans ?_
  rw [show -256*((historyExponent m+60)*A) = 512*A + -256*((historyExponent m+62)*A) by ring,Real.exp_add]
  exact le_trans (le_of_eq (show ε+ε+2*ε+3*ε = 7*ε by ring))
    (mul_le_mul_of_nonneg_right (by linarith only [hA,Real.add_one_le_exp (512*A)]) (Real.exp_pos _).le)

end Board
end Gauge
end Critical.Shield.Method.Vary