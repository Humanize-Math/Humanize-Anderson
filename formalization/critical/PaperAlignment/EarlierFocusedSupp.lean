import PaperAlignment.PowerSmallMask
import PaperAlignment.EarlierFocusedTrigger

/-! Rare-event suppression for actual masks and raw smoothed kernels, using a factor of two in moment order. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedSuppUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {τ : ℝ} {a₀ : ℕ}

def JumpSuppression (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k v o : ℕ) (H : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.rowEntry hl X e.bound e.arc p
    ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
      (∀ i ∈ I, d.JumpTrigger e (S i)) →
      Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*d.paperMajor X H k)

theorem jump_rare_single {e : s.Shot y} {v o : ℕ}
    (h : d.JumpSuppression e X k v o H₁)
    {l : ℕ} (h₁ : k ≤ l) (h₂ : l ≤ k+1) (hl : l ≤ endIndex) (p : PT)
    (hA : 1 ≤ A) {S : Set (ℕ → Ω)} (hS : d.JumpTrigger e S) :
    Bound ν₀ 64 (S.indicator (d.rowEntry hl X e.bound e.arc p)) ((A^v)⁻¹*d.paperMajor X H₁ k) := by
  simpa using h h₁ h₂ hl p ({0} : Finset ℕ) (fun _ => S)
    (by simpa only [Finset.card_singleton,Nat.cast_one] using (one_le_pow₀ hA : 1 ≤ A^o)) (fun _ _ => hS)

theorem jump_rare_kernel {e : s.Shot y} {v o : ℕ}
    (h : d.JumpSuppression e X k v o H₁)
    {l : ℕ} (h₁ : k ≤ l) (h₂ : l ≤ k+1) (hl : l ≤ endIndex) (p p' : PT)
    (hA : 1 ≤ A) :
    let S := {z | A^(-1/8:ℝ) < entrySize (d.room.self_of_nhds.contact e.bound e.arc) p' (Real.exp y) z}
    Bound ν₀ 64 (S.indicator (d.rowEntry hl X e.bound e.arc p)) ((A^v)⁻¹*d.paperMajor X H₁ k) :=
  jump_rare_single (e:=e) h h₁ h₂ hl p hA (Or.inl ⟨p',rfl⟩)

theorem jump_rare_mask {e : s.Shot y} {v o : ℕ}
    (h : d.JumpSuppression e X k v o H₁)
    {l : ℕ} (h₁ : k ≤ l) (h₂ : l ≤ k+1) (hl : l ≤ endIndex) (p : PT)
    (hA : 1 ≤ A) (hj : j < s.grid.k) (i : Fin (s.grid.tiles j).n) :
    let g := d.room.self_of_nhds
    let S := {z | ∃ x, (s.grid.tiles j).label x = i ∧
      (g.mask j z x ≠ 0 ∨ ∃ v D, g.maskRate j z v D x ≠ 0)}
    Bound ν₀ 64 (S.indicator (d.rowEntry hl X e.bound e.arc p)) ((A^v)⁻¹*d.paperMajor X H₁ k) := by
  intro g S
  refine jump_rare_single (e:=e) h h₁ h₂ hl p hA (Or.inr ⟨j,hj,i,?_⟩)
  exact (Room.mask_union W φ g j i).symm

theorem jump_supp_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H ∧ d.JumpSuppression e X k v o H := by
  filter_upwards [jump_support_physical W φ m hβ,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hp hs hcover hsc family hh hδ hgauge K₀ hK hK',
    jump_trigger_estimate W φ m family hh hb hδ hβ] with R hp ht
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

#print axioms jump_supp_physical
#print axioms jump_rare_mask
#print axioms jump_rare_kernel

end Board
end Gauge
end Critical.Shield.Method.Vary