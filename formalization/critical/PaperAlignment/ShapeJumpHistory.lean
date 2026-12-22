import PaperAlignment.ShapeJumpMuted
import PaperAlignment.ShapeSolveCoord

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpHistorySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpHistoryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
variable {lo D r : ℕ} {χ : ℝ}
local notation "π₀" => coord (endLevel+1)
local notation "rslot" => level (F₀.pinned rₛ) N θ k

def shapeHistorySlices (j l lo : ℕ) (u a₁ : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x : UnitTorus,
    ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      Allowance W (sensorRadius (F₀.pinned rₛ) l) 128 (d.shapeEarlierSlice hk.le hi X x) a₁
        (Real.exp ((u-15)*A)) (Real.exp (-16*A)) (Real.exp (-16*A)/2)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shapePulseBound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ {φ : UnitTorusMollifier} {N A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
        Spatial.Small (Tangent.Radii.radius N A θ k) →
        ∀ z, BoundPulse (d.site hk) z (Tangent.Radii.radius N A θ k) κ C := by
  obtain ⟨κ,C,hκ,hC,h⟩ := Spatial.heatAtom_solution (ℕ → Ω) q.beta
  refine ⟨κ,max (probeConstant/β) C,hκ,hC.trans (le_max_right _ _),?_⟩
  intro φ N A θ M s w d k hk hr z y
  let a := d.site hk
  let p := s.scheduled d.fit d.small hk
  let r := Tangent.Radii.radius N A θ k
  let t := Real.log r
  have he : Real.exp t = r := Real.exp_log (d.fit.pos hk)
  have he' : a.S = Real.exp t ^ 2 := (d.site_time hk).trans (congrArg (·^2) he.symm)
  have hu : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have hp : Decay.Prepared (a.b.V z) (Real.exp t) heatCost := d.room.self_of_nhds.prior_prepared p.bound p.arc (Real.exp_pos _) he' z
  have hs : Spatial.Small (Real.exp t) := he.symm ▸ hr
  have heq : pulseUnit a y = Spatial.heatAtom t y := by
    unfold pulseUnit Reading.pulse Spatial.heatAtom
    congr 1
    · rw [he']
    congr 2
  constructor
  · have hb := ((a.G z).le_of_opNorm_le (a.solve z).choose_spec.2 (pulseUnit a y)).trans
      (mul_le_mul_of_nonneg_left (pulse_unit_norm a hu y) (div_pos a.positive q.beta).le)
    exact hb.trans ((le_of_eq (by ring : a.S/β * probeConstant = probeConstant/β*a.S)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) a.positive.le))
  have hh := h hs d.room.self_of_nhds.cube a z rfl he' hp y
  rw [←heq,he,←show a.S = r^2 from d.site_time hk] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) a.positive.le)

theorem shapeShortUniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ) (hγ : 0 < γ) :
    ∀ᶠ A in atTop, ∀ {N θ : ℝ} {F : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F.pinned rₛ) w N θ M) {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
      d.Channels → d.NoiseAgrees k → d.EnergyRow hk (Real.exp (γ*A)) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)) ∧
        ∀ {i D : ℕ}, d.WideGuard hk i D → ∀ X x, d.shapeShortResponse hk X i D x E
          (Real.exp (4*γ*A)) (Real.exp (-42*A)) := by
  obtain ⟨κ,C,hκ,_,h⟩ := shapePulseBound W m B
  filter_upwards [local_price q hγ,remote_price C (historyExponent m+16) hκ,
    cube_price M,Spatial.face_small (show (0:ℝ)<1/100 by norm_num),
    eventually_ge_atTop m.dependency] with A hp he hd hs hm
  intro N θ F rₛ w d k hk hg ha hE
  obtain ⟨E,hb,hf,hE⟩ := hE
  refine ⟨E,hb,hf,?_⟩
  intro i D hi X x
  have ht := d.fit.pos hk
  let r := Tangent.Radii.radius N A θ k
  have hr : r ≤ Real.exp (-A/100) := (Real.log_le_iff_le_exp ht).mp (d.radius_upper hk)
  have hc : Spatial.Small r := hs.shrink ht (by
    rw [show -(1/100)*A = -A/100 by ring]; linarith only [hr,ht])
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  have hl := ((F.pinned rₛ).scheduled d.fit d.small hk).bound
  have hA := F.pos
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hu : ∀ z, ‖(d.room.self_of_nhds).jointRate (coord (F.grid.firstFace
      (-Critical.Budget.a*A)+1)) (level (F.pinned rₛ) N θ k) z‖ ≤ Real.exp ((historyExponent m+16)*A) :=
    fun z => ((d.room.self_of_nhds).jointRate_bound _ hl z).trans ((hg _ hl).trans hv)
  obtain ⟨hq,hT,hx⟩ := hd d.fit
  refine d.shapeShortResponseBound hk X hi x hn hm ha ?_ hc.unit hκ.le (h d hk hc) hq hu
    (he hT) (Real.one_le_exp_iff.mpr (by positivity)) (Real.exp_pos _).le
    (hp (by positivity) hT ((Nat.cast_le.mpr hl).trans F.grid.count)) hE
  have hh := (mul_le_mul_of_nonneg_left hr (show 0 ≤ A^3 by positivity)).trans hx
  linarith only [hh]

theorem shapeRestartHistory (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (hχ : 0 < χ)
    (hD : r+4 ≤ D) :
    ∀ᶠ A in atTop, ∀ {N C : ℝ} {F : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F.pinned rₛ) w N θ M) {j l : ℕ} {J u a₁ : ℝ} {X : TangentV},
      Regime C N θ → d.shapeRegister J j l (j-r) D 15 a₁ (Real.exp ((u-15)*A)) X →
      d.ActiveEnergies j χ → d.shapeHistorySlices j l (j-r) u a₁ X →
      d.shapeRestarts j l (j-r) D 15 (strip χ A*a₁) (Real.exp ((u-14)*A)) X := by
  filter_upwards [shapeShortUniform W φ ψ m B M (div_pos (rowRate_pos hχ θ) (by norm_num : (0:ℝ) < 4)),
    shape_coord_small (W:=W) (B:=B) φ ψ m, row_expense hχ θ D, row_upper β M, annularGain_large 128,
    eventual_price D 16, eventually_ge_atTop (2*max φ.radius ψ.radius),eventually_ge_atTop m.d.φ.radius]
      with A hs hc hp hu hn hP hφ hm
  intro N C F rₛ w d j l J u a₁ X hr hi ha ht
  have hg : d.Channels := hc (r:=rₛ) d.room.self_of_nhds ((show A/2 ≤ A by
    linarith only [F.pos]).trans hi.plate.1) _
  have h : d.shapeRegister J j l (j-r) D 16 a₁ (Real.exp ((u-15)*A)) X :=
    ⟨hi.last,hi.slot,hi.plate,hi.length,hi.calibrated,hP,hi.one,hi.two,hi.rows⟩
  refine d.shapeRestartChecked h hχ hp (hu d.fit) hn hg ?_
  intro k hk hk' hk₀ x
  obtain ⟨i,hl,hi,hx⟩ := ht k hk hk' hk₀ x
  have hlen : (k:ℝ) ≤ A := (Nat.cast_le.mpr (Nat.le_succ_of_le hk')).trans h.length
  have hw := d.wide_guard hk₀.le hr h.plate hlen hφ hm hD (by omega : k ≤ i+r)
  obtain ⟨hy,hz⟩ := ha k hk hk' hk₀.le
  obtain ⟨E,hE,hf,hb⟩ := hs d hk₀.le hg hy hz
  have he := hb hw X x
  rw [show 4*(rowRate θ χ/4) = rowRate θ χ by ring] at he
  exact ⟨i,hl,hi,E,hE,hf,he,hx⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end
