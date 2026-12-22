import PaperAlignment.EarlierFocusedReady

/-! Use one common history price in both windows. No choice of a particular board or schedule is needed when fixing the large-B threshold. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedChoiceUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

set_option maxHeartbeats 8500000

theorem ready_jump_rows_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (D₀ χ γ D V L : ℝ) (a c g : EarlierDrift),
        2 ≤ D₀ ∧ 0 < χ ∧ 0 < γ ∧ 0 < D ∧ 0 ≤ L ∧
        ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ, ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ κ ∧
        ∀ Z : ℝ, 30 ≤ Z →
        let f := largePower θ (chosenPower Z) (2*n)
        ∃ (g₀ : TrueRule q) (ρ τ : ℝ), 0 < ρ ∧ 0 < τ ∧ ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            let T := jumpShortFactor φ m g₀ g N θ A κ η ρ (jumpFactor a c A n f V) D L n f
            d.JumpRange e X k H K₀ τ (2*T*Real.exp (τ*D₀)) := by
  filter_upwards [ready_jump_observations W φ b₀ hb₀' hβ,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  have hK₁ : 0 ≤ K₀ := by linarith only [hK]
  filter_upwards [hp m hprice hs hcover hsc family hh hδ hgauge K₀ hK₁ hK',
    jump_far_rows family hh hb hδ hβ hcover hK'] with R hp hf
  filter_upwards [hp,hf] with J hp hf
  obtain ⟨n,D₀,χ,γ,D,V,L,a,c,g,hD₀,hχ,hγ,hD,hL,hp⟩ := hp
  obtain ⟨δ,γ₀,hδ',hγ₀,hf⟩ := hf
  refine ⟨n,D₀,χ,γ,D,V,L,a,c,g,hD₀,hχ,hγ,hD,hL,?_⟩
  intro θ hθ M
  obtain ⟨E,hE,hf⟩ := hf M
  obtain ⟨κ,η,hκ,hη,hη',hp⟩ := hp hθ M
  refine ⟨κ,η,hκ,hη,hη',?_⟩
  intro Z hZ f
  obtain ⟨g₀,hp⟩ := hp K₀ Z hZ
  obtain ⟨ρ,hρ⟩ := jump_pace g₀ g n hη hχ hγ (by linarith only [hE] : 0 < E)
  have hp₀ := hρ.pos
  let τ := min (ρ/960) (min δ γ₀)
  have ht : 0 < τ := by unfold τ; positivity
  refine ⟨g₀,ρ,τ,hp₀,ht,?_⟩
  filter_upwards [hp,hf,eventually_ge_atTop E,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hp hf hN hlog
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX
  have hh₁ : d.JumpRows e X k n f g₀ g H κ η K₀ K₀
      (jumpFactor a c A n f V*d.paperMajor X H k) D L χ γ D₀ := by
    rw [←jump_factor_mul]
    intro l hj hj'
    exact hp d hr hx hrun hfilter hk y hl hu hcut e X hX hj hj'
  have hH := (norm_nonneg _).trans hX
  have hQ := d.floor_le_paperMajor hk.le X hH hlog
  intro T l hj hj'
  exact jump_ranges (e:=e) hk.le hH hQ hK hρ (jump_factor_nn a c V n f s.pos.le) hE
    (hN.trans d.fit.low) hD₀ ht (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    hh₁ (hf d hr hx hrun hk y hl hu e X hX) hj hj'

theorem ready_jump_support_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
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
  filter_upwards [ready_jump_rows_physical W φ b₀ hb₀' hβ] with B hp
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hp m hprice hs hcover hsc family hh hδ hgauge K₀ hK hK'] with R hp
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

theorem ready_jump_every_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H := by
  filter_upwards [ready_jump_initial_physical W φ b₀ hb₀' hβ,ready_jump_support_physical W φ b₀ hb₀' hβ] with B hs hl
  intro q m hprice K u hsetup hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hs m hprice hsetup hcover hsc family hh hδ hgauge K₀ hK hK',
    hl m hprice hsetup hcover hsc family hh hδ hgauge K₀ hK hK'] with R hs hl
  filter_upwards [hs,hl] with J hs hl
  obtain ⟨n,hl⟩ := hl
  intro θ hθ M
  let f := largePower θ (chosenPower 30) (2*n) + 2
  obtain ⟨b,γ,hγ,hl⟩ := hl hθ M 30 le_rfl
  obtain ⟨a,τ,hτ,hs⟩ := hs hθ M f
  refine ⟨max a b,min τ γ,lt_min hτ hγ,?_⟩
  filter_upwards [hs,hl] with N hs hl
  intro A C x₀ s d hr hx hrun hfilter k hk y h₁ h₂ e X H hX
  have hA := d.fit.positive.le.trans d.fit.low
  have hQ := (d.charge_nn hk.le X).trans
    (d.charge_le_paperMajor hk.le X ((norm_nonneg _).trans hX))
  rcases le_total (Real.exp y) ((⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0) with hcut | hcut
  · exact jump_enlarge (e:=e) hA hQ (le_max_left a b) (min_le_left τ γ)
      (hs d hr hx hrun hfilter hk y h₁ h₂ hcut e X hX)
  exact jump_enlarge (e:=e) hA hQ (le_max_right a b) (min_le_right τ γ)
    (hl d hr hx hrun hfilter hk y h₁ h₂ hcut e X hX)

#print axioms ready_jump_every_window

end Board
end Gauge
end Critical.Shield.Method.Vary