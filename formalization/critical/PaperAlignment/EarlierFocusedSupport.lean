import PaperAlignment.SuppUnion
import PaperAlignment.EarlierFocusedJoined
import PaperAlignment.EarlierFocusedGrowth
import PaperAlignment.EarlierNearGeometry

/-! Polynomial row estimate in L¹²⁸, all distances, and L⁶⁴ suppression on polynomial lists of rare events. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedSupportUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem jump_rare_input {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {F : α → ℂ} {Q : ℝ} {a v o : ℕ} (hA : 0 < A) (hQ : 0 ≤ Q)
    (h : Bound μ 128 F (A^a*Q)) {ι : Type} (I : Finset ι) (S : ι → Set α)
    (hI : (I.card:ℝ) ≤ A^o)
    (he : ∀ i ∈ I, MeasurableSet (S i) ∧ μ.real (S i) ≤ ((A^(a+v+o))⁻¹)^128) :
    Bound μ 64 ((⋃ i ∈ I, S i).indicator F) ((A^v)⁻¹*Q) := by
  let D := (A^(a+v+o))⁻¹
  have hd : 0 ≤ D := by unfold D;positivity
  have hh (i : ι) (hi : i ∈ I) : Bound μ 64 ((S i).indicator F) (A^a*Q*D) := by
    obtain ⟨hm,he'⟩ := he i hi
    refine ((h.shorten (by decide : 64 ≤ 128) (by decide) (S i)).indicator hm).mono ?_
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow measureReal_nonneg he'
      (by norm_num : (0:ℝ) ≤ 1/(64:ℕ)-1/(128:ℕ))).trans_eq ?_) h.pos
    change (D^128)^((1:ℝ)/(64:ℕ)-1/(128:ℕ)) = D
    rw [←Real.rpow_natCast_mul hd]
    norm_num
  have hx := SmallBall.indicator_union I S (by decide) h.measured (fun i hi => (he i hi).1) hh
  refine hx.mono ((mul_le_mul_of_nonneg_right hI (by positivity)).trans_eq ?_)
  unfold D
  rw [pow_add,pow_add]
  field_simp
  ring

def JumpRare (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k a : ℕ) (H : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.rowEntry hl X e.bound e.arc p
    Bound ν₀ 128 V (A^a*d.paperMajor X H k) ∧
    ∀ v o : ℕ, ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
      (∀ i ∈ I, MeasurableSet (S i) ∧ (ν₀).real (S i) ≤ ((A^(a+v+o))⁻¹)^128) →
      Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*d.paperMajor X H k)

theorem jump_range_rare {e : s.Shot y} (hA : 2 ≤ A) (hK : 2 ≤ K₀) (hH : 0 ≤ H₁)
    (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (h : d.JumpRange e X k H₁ K₀ τ (A^a₀)) :
    d.JumpRare e X k (a₀+1) H₁ := by
  intro l hl hl' hl₀ p V
  have h₀' := (mul_nonneg (Real.exp_pos _).le hH).trans hQ
  have he : Real.exp (-(K₀+2)*A)*H₁ ≤ d.paperMajor X H₁ k :=
    le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hK s.pos.le,s.pos])) hH) hQ
  have hp := (h hl hl' hl₀ p 0 le_rfl).1 (by rw [zero_mul];exact dist_nonneg)
  rw [mul_zero,neg_zero,Real.exp_zero,one_mul] at hp
  have h₁ : 1 ≤ A^a₀ := one_le_pow₀ (by linarith only [hA] : 1 ≤ A)
  have h₂ : d.paperMajor X H₁ k ≤ A^a₀*d.paperMajor X H₁ k := le_mul_of_one_le_left h₀' h₁
  have h₃ : Bound ν₀ 128 V (A^(a₀+1)*d.paperMajor X H₁ k) := by
    refine hp.mono ((add_le_add le_rfl (he.trans h₂)).trans ?_)
    rw [←two_mul,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_right hA (h₀'.trans h₂)
  exact ⟨h₃,fun v o {ι} I S hI he => jump_rare_input s.pos h₀' h₃ I S hI he⟩

theorem jump_range_grow {e : s.Shot y} {T T' : ℝ}
    (hQ : 0 ≤ d.paperMajor X H₁ k) (h : d.JumpRange e X k H₁ K₀ τ T)
    (hh : T ≤ T') : d.JumpRange e X k H₁ K₀ τ T' := by
  intro l hl hl' hl₀ p V u hu S
  have he := h hl hl' hl₀ p u hu
  have hx := add_le_add (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ Real.exp (-(τ*u))*d.paperMajor X H₁ k))
    (le_refl (Real.exp (-(K₀+2)*A)*H₁))
  exact ⟨fun hd => (he.1 hd).mono hx,fun U hU hW => (he.2 U hU hW).mono hx⟩
def JumpPaper (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k a : ℕ) (H K₀ τ : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.rowEntry hl X e.bound e.arc p
    ∀ u : ℝ, 0 ≤ u →
      let S := A^a*(Real.exp (-(τ*u))*d.paperMajor X H k) + Real.exp (-(K₀+2)*A)*H
      (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
      ∀ U : ℝ, (if l = k then u else u+motionWindow M N θ)*Real.exp y ≤ U →
        Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z) S

theorem jump_range_geometry {e : s.Shot y} (hk : k ≤ endIndex) (hr : Regime C N θ)
    (hs : rad k ≤ Real.exp y) (hw : 4*(16*|M|+2) ≤ N^(θ/2))
    (h : d.JumpRange e X k H₁ K₀ τ (A^a₀)) :
    d.JumpPaper e X k a₀ H₁ K₀ τ := by
  intro l hl hl' hl₀ p V u hu S
  obtain ⟨h₁,h₂⟩ := h hl hl' hl₀ p u hu
  refine ⟨h₁,?_⟩
  intro U hU
  by_cases hx : l = k
  · rw [if_pos hx] at hU
    refine h₂ U hU ?_
    intro h₀' j hj
    have hu₂ : 2 ≤ u := le_trans (by norm_num : (2:ℝ) ≤ 4) ((le_max_left _ _).trans h₀')
    have hjk : j < k := hj.trans_eq hx
    have hs' := (d.fit.site_le hr hjk hk).trans hs
    exact (d.earlier_window_next (hjk.trans_le hk) hw hs' hu₂).trans hU
  rw [if_neg hx] at hU
  refine h₂ U ((d.earlier_window_inside hs hu).1.trans hU) ?_
  intro _ j hj
  have hs' := (d.fit.site_le hr (by omega : j ≤ k) hk).trans hs
  exact (d.earlier_window_inside hs' hu).2.trans hU

set_option maxHeartbeats 6300000

theorem jump_support_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ,
        ∀ {θ : ℝ}, 0 < θ → ∀ M Z : ℝ, 30 ≤ Z →
        let f := largePower θ (chosenPower Z) (2*n)
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H := by
  filter_upwards [jump_rows_physical W φ m hβ] with B hp
  intro K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hp hs hcover hsc family hh hδ hgauge K₀ hK hK'] with R hp
  filter_upwards [hp] with J hp
  obtain ⟨n,D₀,χ,γ,D,V,L,a,c,g,_,_,_,_,_,hp⟩ := hp
  refine ⟨n,?_⟩
  intro θ hθ M Z hZ f
  obtain ⟨κ,η,_,_,_,hp⟩ := hp hθ M
  obtain ⟨g₀,ρ,τ,_,ht,hp⟩ := hp Z hZ
  obtain ⟨d₀,hd⟩ := jump_rows_polynomial φ m g₀ a c g θ κ η ρ τ V D L D₀ n f
  refine ⟨d₀,τ,ht,?_⟩
  filter_upwards [hp,hd,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (half_pos hθ)).eventually (eventually_ge_atTop (4*(16*|M|+2))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hp hd hN hw hlog
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX
  have hH := (norm_nonneg _).trans hX
  have hQ := d.floor_le_paperMajor hk.le X hH hlog
  have h₀' := (mul_nonneg (Real.exp_pos _).le hH).trans hQ
  have h₁ := ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans (hd A d.fit.low)
  have he : d.JumpRange e X k H K₀ τ (A^d₀) := by
    intro l hj hj'
    exact jump_range_grow (e:=e) h₀'
      (hp d hr hx hrun hfilter hk y hl hu hcut e X hX) h₁ hj hj'
  exact ⟨jump_range_geometry (e:=e) hk.le hr hl hw he,
    jump_range_rare (e:=e) (hN.trans d.fit.low) hK hH hQ he⟩

#print axioms jump_support_physical

end Board
end Gauge
end Critical.Shield.Method.Vary