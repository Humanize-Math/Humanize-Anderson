import PaperAlignment.PowerSigmaSmall
import PaperAlignment.EarlierFocusedSupp

/-! Arbitrary heat ratio for the event kernel. The tangent readout remains Reading.report. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedSigmaUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}

variable [HeatRatio]
def JumpTriggerRatio (d : Board s w N θ M) (e : s.Shot y) (S : Set (ℕ → Ω)) :=
  (∃ p : PT, S = {z | A^(-1/8:ℝ) < entrySizeRatio (d.room.self_of_nhds.contact e.bound e.arc) p (Real.exp y) z}) ∨
  (∃ j < s.grid.k, ∃ i : Fin (s.grid.tiles j).n, S = d.room.self_of_nhds.alarmCell j i)

theorem jump_trigger_ratio_estimate
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Family m)
    (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ D : ℕ, ∀ᶠ N in atTop,
      ∀ {A θ M C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (e : s.Shot y) {S : Set (ℕ → Ω)}, d.JumpTriggerRatio e S →
        MeasurableSet S ∧ (ν₀).real S ≤ ((A^D)⁻¹)^128 := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  have ht' : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [jump_activation_end (W:=W) (φ:=φ) family hh hb hδ hβ hT,
    eventually_gt_atTop (0:ℝ)] with R ha hR
  filter_upwards [ha,ht'.eventually (turn_ratio W φ m hb family hT hh hδ hβ
    (by positivity : 0 < 2*R))] with J ha ht
  obtain ⟨C,hC,ht⟩ := ht
  intro D
  obtain ⟨N₀,h₀'⟩ := eventually_atTop.1 (ha.and (ht.and
    ((Room.entry_priceRatio (β:=β) (μ:=ν₀) D hC.le).and ((green_rate_zero D).eventually (ge_mem_nhds q.beta)))))
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*(Real.log thermalSpan/2+1)))] with N hN hN' hlog
  intro A θ M C' x s d hr hx hrun k hk y hl hu e S hS
  have hA := hN'.trans d.fit.low
  obtain ⟨ha,ht,hg,hd⟩ := h₀' A (hN.trans d.fit.low)
  let h := d.room.self_of_nhds
  rcases hS with ⟨p,rfl⟩ | ⟨j,hj,i,rfl⟩
  · have hi := (d.earlier_shot_horizon e hβ hk hl hu).2.2
    have hstart : s.grid.logPoint 0 ≤ -A := by
      rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),s.grid.start]
      have hτ := micro_sq_le (L:=2+1) (by norm_num) hb (record s.pos 0).i
      have ht₀ := micro_pos (s.start 0).hl (s.start 0).hb (record s.pos 0).i
      have he := Real.log_le_log (Real.sqrt_pos.mpr ht₀) (Real.sqrt_le_sqrt hτ)
      rwa [record_scale,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at he
    have hu₀ : Real.exp (-A+Real.log thermalSpan/2) ≤ Tangent.Radii.radius N A θ 0 := by
      refine le_trans ?_ (d.fit.brackets (Nat.zero_le _)).1
      rw [d.fit.time_zero,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      refine le_trans (mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by
        linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le) ?_
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hlog])
    have hy : s.grid.logPoint 0 ≤ y-Real.log thermalSpan/2 :=
      hstart.trans (le_sub_iff_add_le.mpr (Real.exp_le_exp.mp
        (hu₀.trans ((d.fit.site_le hr (Nat.zero_le k) hk.le).trans hl))))
    have ht' := ((Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu).trans (d.radius_upper hk)
    have hβ' : y < -β*A := by
      linarith only [ht',mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos]
    have hn := Nat.mul_pos (by decide : 0 < 2) (Green.orderAt_pos s.pos)
    have hz := hg (Real.exp_pos y) (h.contact e.bound e.arc) p (ht h hx hrun hi e.arc hy hβ' _ hn p)
    refine ⟨measurableSet_lt measurable_const (Room.entry_measRatio _ _ _),?_⟩
    refine (measureReal_mono ?_).trans (hz.trans
      ((div_le_self (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 8)).trans (jump_inverse D hA)))
    intro z hz
    exact lt_of_le_of_lt (half_le_self (by have := s.pos;positivity : 0 ≤ A^(-1/8:ℝ))) hz
  have he : (ν₀).real (h.alarmCell j i) ≤ Real.exp (-β*A) := by
    rw [Room.alarmCell,m.readMask_real]
    exact ha h (neg_neg A) hx hrun j hj i
  exact ⟨h.occupied_meas j i,he.trans ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hd) s.pos.le)).trans (jump_inverse D hA))⟩

def JumpSuppressionRatio (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k v o : ℕ) (H : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.rowEntry hl X e.bound e.arc p
    ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
      (∀ i ∈ I, d.JumpTriggerRatio e (S i)) →
      Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*d.paperMajor X H k)

theorem jump_supp_ratio_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ,
        ∀ {θ : ℝ}, 0 < θ → ∀ M Z : ℝ, 30 ≤ Z →
        let f := largePower θ (chosenPower Z) (2*n)
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ v o : ℕ,
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H ∧ d.JumpSuppressionRatio e X k v o H := by
  filter_upwards [jump_support_physical W φ m hβ,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hp hs hcover hsc family hh hδ hgauge K₀ hK hK',
    jump_trigger_ratio_estimate W φ m family hh hb hδ hβ] with R hp ht
  filter_upwards [hp,ht] with J hp ht
  obtain ⟨n,hp⟩ := hp
  refine ⟨n,?_⟩
  intro θ hθ M Z hZ f
  obtain ⟨a,τ,ht',hp⟩ := hp hθ M Z hZ
  refine ⟨a,τ,ht',?_⟩
  intro v o
  filter_upwards [hp,ht (a+1+v+o)] with N hp ht
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX
  obtain ⟨h₁,h₂⟩ := hp d hr hx hrun hfilter hk y hl hu hcut e X hX
  refine ⟨h₁,h₂,?_⟩
  intro l hj hj' hl₀ p V ι I S hI he
  exact (h₂ hj hj' hl₀ p).2 v o I S hI (fun i hi => ht d hr hx hrun hk y hl hu e (he i hi))

#print axioms jump_supp_ratio_physical


end Board
end Gauge
end Critical.Shield.Method.Vary