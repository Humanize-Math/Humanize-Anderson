import Critical.TransitSparseSensors

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseColumnsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room
open Tangent.Even
open scoped ENNReal
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

def mass (s : Gauge W φ m B A) (l : ℕ) (i : Fin (s.grid.tiles l).n) :=
  (volume : Measure UnitTorus).real (region s l i)

theorem mass_nn (s : Gauge W φ m B A) (l : ℕ) (i : Fin (s.grid.tiles l).n) :
    0 ≤ mass s l i := measureReal_nonneg

/-- On an activated cell, only the unmarked and the marked local columns
are needed. The scaling is the square root of the actual volume of the
cell times the free scalar response. -/
def LocalColumns (l : ℕ) (i : Fin (s.grid.tiles l).n) (F G : ℝ) :=
  ∃ f g : (ℕ → Ω) → ℝ, Bound ν 64 f F ∧ Bound ν 32 g G ∧ (∀ z, 0 ≤ f z) ∧ (∀ z, 0 ≤ g z) ∧
    ∀ᵐ z ∂ν, z ∈ h.alarmCell l i →
      forward (a₀) z (region s l) (measurable_region s l) (blur s l) i ≤
        (a₀).base*Real.sqrt (mass s l i)*f z ∧
      marked (a₀) (b₀) z (region s l) (measurable_region s l) (blur s l)
        (sandwich (b₀) z v.2.1 (V (i₀) z)) i ≤ (a₀).base*Real.sqrt (mass s l i)*g z

def Columns := ∀ l ∈ Finset.Ico (i₀) (j₀),
  ∃ F G H : ℝ, q.setup.M * (F*G + sensorFactor m*H*(F*F)) ≤ source β A v ∧
    Sensor (y := y) h v V l H ∧ ∀ i, LocalColumns p r h v V l i F G

theorem single (l : ℕ) (hl : l < j₀) (i : Fin (s.grid.tiles l).n) {F G H : ℝ}
    (hc : q.setup.M * (F*G + sensorFactor m*H*(F*F)) ≤ source β A v)
    (hs : Sensor (y := y) h v V l H) (hh : LocalColumns p r h v V l i F G) :
    ∃ U : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ U z) ∧ AEStronglyMeasurable U ν ∧
      eLpNorm U 16 ν ≤ ENNReal.ofReal (source β A v/s.grid.t (l+1)*mass s l i) ∧
      ∀ᵐ z ∂ν, z ∈ h.alarmCell l i → joint p r h v V l i z ≤ U z := by
  obtain ⟨d,hD,hd,hq⟩ := sensor p h v V l hl hs i
  obtain ⟨f,g,hf,hg,hF,hG,he⟩ := hh
  have ht := s.grid.pos (l+1)
  have he' := mass_nn s l i
  have hμ : (ν) univ ≤ 1 := (Measure.restrict_le_self _).trans (by simp)
  have hm := mul_nonneg (div_nonneg q.setup.nonneg ht.le) he'
  have hu := (compound hμ hm hf hg hd).mono (allocation ht he' hc)
  refine ⟨_,?_,hu.measured,?_,?_⟩
  · intro z
    exact mul_nonneg hm (add_nonneg (mul_nonneg (hF z) (hG z))
      (mul_nonneg (hD z) (mul_nonneg (hF z) (hF z))))
  · simpa only [Nat.cast_ofNat] using hu.upper
  filter_upwards [he] with z hz
  intro hi
  refine total_local (a₀) (b₀) z (region s l) (measurable_region s l) (blur s l)
    (h.mask l z) (h.maskRate l z v (V l z)) q.setup.nonneg ht _ i ?_
    (hD z) he' (hF z) (hq z) (hz hi).1 (hz hi).2
  intro u _
  have hx : h.mask l z u ∈ Icc (0:ℝ) 1 :=
    m.range W s.grid h.symbol ⌊A⌋₊ l (h.stage l) (restore W z) u
  exact (abs_of_nonneg hx.1).trans_le hx.2

theorem of_columns (hd : Columns p r h v V) : CellsBound p r h v V := by
  refine ⟨joint p r h v V,joint_bound p r h v V,?_⟩
  intro l hl
  obtain ⟨F,G,H,hc,hs,hf⟩ := hd l hl
  choose U hu using fun i => single p r h v V l (Finset.mem_Ico.mp hl).2 i hc hs (hf i)
  refine ⟨fun i => source β A v/s.grid.t (l+1)*mass s l i,U,?_,?_,hu⟩
  · intro i
    exact mul_nonneg (div_nonneg (by unfold source; positivity) (s.grid.pos _).le) (mass_nn _ _ _)
  simp only [← Finset.mul_sum,mass,Room.region_price,mul_one,le_refl]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
