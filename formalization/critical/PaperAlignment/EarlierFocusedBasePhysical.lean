import PaperAlignment.EarlierFocusedBaseJoin

/-! Full-law estimates up to any prescribed polynomial multiple of the microscopic radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedBasePhysicalUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}

set_option maxHeartbeats 8500000

theorem jump_initial_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ (M : ℝ) (F : ℕ),
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          Real.exp y ≤ (⌊A⌋₊:ℝ)^F * Tangent.Radii.radius N A θ 0 →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H := by
  let H₀ := 256*(historyExponent m+62)
  have hH₀ : 0 ≤ H₀ := by have := historyExponent_nonneg m;unfold H₀; positivity
  filter_upwards [earlier_physical_short W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨L₀,c,D₀,G,L,α,_,hD₀,_,_,_,hp⟩ := hp q m hs hsc family hT hh hδ hgauge
  filter_upwards [hp K₀ (by linarith only [hK]) hK',
    jump_far_rows family hh hb hδ hβ hcover hK',
    jump_reserve_history family hh hb hδ hβ hT hcover] with R hp hf hb₀
  filter_upwards [hp,hf,hb₀] with J hp hf hb₀
  obtain ⟨a₀,n,r,r',l,D₁,J₁,F₁,δ,hD₁,_,_,hδ',hp⟩ := hp
  obtain ⟨δ₀,γ₀,hδ₀,hγ₀,hf⟩ := hf
  intro θ hθ M F
  let Z := (F:ℝ)+30
  have hZ : 30 ≤ Z := by unfold Z; linarith only [Nat.cast_nonneg (α:=ℝ) F]
  let f := largePower θ (chosenPower Z) (2*n)
  have hF : F ≤ f+2 := by
    have hu : (F:ℝ) < (f:ℝ) := lt_of_le_of_lt (by unfold Z;linarith : (F:ℝ) ≤ Z)
      (large_exponent _ _ _)
    have hF' : F < f := by exact_mod_cast hu
    omega
  obtain ⟨κ,η,_,hη,_,hp⟩ := hp hθ M
  obtain ⟨_,hp⟩ := hp K₀ Z hZ
  obtain ⟨E,hE,hf⟩ := hf M
  obtain ⟨ρ,τ,hρ,hρ₁,hρ₂,hρ₃,hρ₄,hτ,hτ₁,hτ₂,hτ₃⟩ :=
    jump_base_pace a₀ n hη hδ' hE hδ₀ hγ₀
  obtain ⟨a,hpoly⟩ := jump_base_poly φ m a₀ θ κ η τ D₁ J₁ F₁ f r' l
  have h₀' : 1 ≤ earlierDilation n*240 := by
    unfold earlierDilation
    linarith only [show (1:ℝ) ≤ 1200^(2*n) from one_le_pow₀ (by norm_num)]
  refine ⟨a,τ,hτ,?_⟩
  filter_upwards [hp,hf,hb₀,hpoly,jump_global_moments W φ m B hh,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop E,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hp hf hb₀ hpoly hg hN he hlog
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX
  have ha := hN.trans d.fit.low
  have hA : 1 ≤ A := by linarith only [ha]
  have hH := (norm_nonneg _).trans hX
  have hQ := d.floor_le_paperMajor hk.le X hH hlog
  have hA₀ : 1 ≤ (⌊A⌋₊:ℝ) := by
    linarith only [ha,Nat.lt_floor_add_one A]
  have hcut' := hcut.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hA₀ hF) (d.fit.pos (Nat.zero_le _)).le)
  obtain ⟨D,E₀,Y,F',hm₁,hp₁,hm₂,hp₂,_,hw⟩ := hp.2 d hr hx hrun
  obtain ⟨e',hread⟩ := hw hk y hl hu
  obtain ⟨_,hb',hc⟩ := hread.2.2.1 hcut'
  obtain ⟨_,hpos,hsize⟩ := d.earlier_board_strength hx
  have hw₀ : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    nlinarith only [hsize,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x₀.2.1)]
  let i := (f+2)*2+4
  let S := earlierFirstTariff q A J₁ F₁ i (i*l)
  let T := jumpBaseFactor φ m a₀ N θ A κ η S f r'
  have hh₀ : d.JumpInner e X k H E D₁ ρ T (earlierDilation n*240) := by
    intro l hj hl₀
    exact jump_base_rows (d:=d) (e:=e) (κ:=κ) (η:=η) (a₀:=a₀) (g₁:=r') (f:=f) (S:=S) (n:=n) hk hX hl hcut' hQ
      hK hρ hρ₁ hρ₂ hρ₃ hρ₄ (he.trans d.fit.low) hA hb' hc hm₂ hm₁
      (hb₀ d hx hrun hfilter e hp₂ hp₁)
      (fun {l} hl p => hg d hw₀ hv X hX hl e p) hj hl₀
  have hh₁ : d.JumpRange e X k H K₀ τ (2*T*Real.exp (τ*D₁)) := by
    intro l hj hj'
    exact jump_window_join (e:=e) hk.le hH (show 2 ≤ T from le_max_left _ _) h₀'
      (by linarith only [hD₀,hD₁] : 2 ≤ D₁) hτ hτ₁ hτ₂ hτ₃ hh₀
      (hf d hr hx hrun hk y hl hu e X hX) hj hj'
  have h₁ : 2*T*Real.exp (τ*D₁) ≤ A^a :=
    ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans (hpoly A d.fit.low)
  have h₂ : d.JumpRange e X k H K₀ τ (A^a) := by
    intro l hj hj'
    exact jump_range_grow (e:=e) ((mul_nonneg (Real.exp_pos _).le hH).trans hQ) hh₁ h₁ hj hj'
  exact ⟨jump_range_geometry (e:=e) hk.le hr hl hp.1 h₂,
    jump_range_rare (e:=e) (by linarith only [ha]) hK hH hQ h₂⟩

#print axioms jump_initial_physical

end Board
end Gauge
end Critical.Shield.Method.Vary