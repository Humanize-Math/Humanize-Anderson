import PaperAlignment.CommonPrescribedHeat
import PaperAlignment.AnchorPrepared

/-! The reference heat symbol is constant, while the actual bare
symbol and the clipped potential can move.  The mesh face may be
the final face of the physical course. -/
noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance commonPrescribedFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/128)) (B s : ℝ)

structure Face where
  i : Cutoff
  ready : Prepared W φ m B i
  c : ℝ
  G : KineticMatrix
  symm : ∀ a b, G a b = G b a
  cube : matrixCube G (1/16)
  corridor : Record.Corridor i.length i
  mass : |c| ≤ 2*Real.exp (2*i.length)
  near : ∀ j k, |G j k - Gₐ j k| ≤ ((⌊i.length⌋₊:ℝ)^4)⁻¹
  offset : |i.y * Real.sqrt Gₐ.det / i.length - 1| ≤ 2*β/1000
  r : Mesh q.setup i.length (micro (2+1) B i)
  j : ℕ
  valid : j ≤ r.k
  onArc : -s ∈ r.arc j

namespace Face
variable {W φ m B s} (a : Face W φ m (Gₐ := Gₐ) B s)
local notation "g" => enlarge a.cube (show (1:ℝ)/16 ≤ 1/8 by norm_num)
local notation "gₐ" => enlarge hₐ (show (1:ℝ)/128 ≤ 1/8 by norm_num)
local notation "offset₀" => a.i.y * Real.sqrt Gₐ.det / a.i.length - 1

def source : Course (Space Ω) m :=
  physical W φ m (2+1) B a.i.length a.i a.c offset₀ g gₐ a.ready.start.good.2.1.1 a.r

theorem lower (z : Space Ω) : Screen.Lower (matrixHeat Gₐ gₐ)
    (Screen.form (((a.source hₐ).pre a.j).A z)) (HeatSymbol.time s) (10*q.setup.δ) := by
  obtain ⟨_,_,_,_,_,h,_⟩ := (a.ready.joint a.cube hₐ a.symm a.corridor a.mass a.near a.offset).2 a.r
  let he := a.r.onArc a.valid a.onArc
  have hh := (h z a.j a.valid (HeatSymbol.time (- -s)) he.before he.after).1
  rw [neg_neg] at hh
  exact hh

def view : Exposure (Space Ω) gₐ s (10*q.setup.δ) where
  bare := (a.source hₐ).pre a.j
  pos := mul_pos (by norm_num) q.setup.pos
  lower := a.lower hₐ

theorem symbol : (a.view hₐ).bare.ref.D = (matrixKinetic a.G g).D :=
  (physical_symbols (x:=offset₀) (c:=a.c) W φ m g gₐ a.ready.start.good.2.1.1 a.r a.j).1

def allowance := q.setup.potential / micro (2+1) B a.i

theorem bound (z : Space Ω) : ‖(a.view hₐ).bare.V z‖ ≤ a.allowance := by
  obtain ⟨_,_,_,_,h,_⟩ := (a.ready.joint a.cube hₐ a.symm a.corridor a.mass a.near a.offset).2 a.r
  exact h z a.j a.valid

#print axioms bound
#print axioms symbol
end Face
end Critical.Shield.Prescribed
