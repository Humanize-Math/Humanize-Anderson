import Critical.CollarLine
import Critical.LocalRefreshSample

/-! Equality of the physical potential increments on the tape.
Successive full insertions cancel, and the same cancellation holds
for both partially inserted masks of the last layer. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped ContinuousMap FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

def Preserves (v y : Tape j) :=
  ∀ k ≤ j, (m.panel i r B c d a hn j k).m y = (m.panel i r B c d a hn j k).m v

def Clear (i : Cutoff) (B : ℝ) (u : FieldSample) :=
  clampedPotential B i.strength i.ε u = rawPotential i.strength i.ε u

private theorem raw_step (v e : FieldSample) (he : ∀ z, (e z).im = 0) :
    rawPotential i.strength i.ε (v+e) = rawPotential i.strength i.ε v +
      (coupling i.strength i.ε:ℂ) • e := by
  ext z
  let g := coupling i.strength i.ε
  change ((g*(v z+e z).re:ℝ):ℂ) = ((g*(v z).re:ℝ):ℂ) + (g:ℂ)*e z
  rw [Complex.add_re,mul_add,Complex.ofReal_add,Complex.ofReal_mul g (e z).re]
  have hx : ((e z).re:ℂ) = e z := by apply Complex.ext <;> simp [he z]
  rw [hx]

theorem initial_step {v y : Tape j} (e : FieldSample) (he : ∀ z, (e z).im = 0)
    (hy : y 0 = v 0 + e) (hv : Clear i B (v 0)) (hc : Clear i B (y 0)) :
    (base i B c d j).V y = (base i B c d j).V v -
      torusScaledNoiseOperator (coupling i.strength i.ε:ℂ) e := by
  change -(torusMultiplicationCLM (clampedPotential B i.strength i.ε (y 0) -
    ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ))) =
    -(torusMultiplicationCLM (clampedPotential B i.strength i.ε (v 0) -
    ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ))) - _
  rw [hc,hv,hy,raw_step i _ _ he,map_sub,map_sub,map_add,map_smul,
    torusScaledNoiseOperator,torusMultiplicationCLM_apply]
  abel

variable {v y : Tape j}

theorem insert_step (hp : m.Preserves i r B c d a hn j v y)
    (D : UnitTorusOperator) (hD : (base i B c d j).V y = (base i B c d j).V v - D)
    (k : ℕ) (hk : k ≤ j) :
    ∀ x : Cells.Mask (r.tiles k).n,
      let l := m.staged i r B c d a hn j k
      (l.sample x).V y = (l.sample x).V v - D := by
  have ha (b : ℕ) (hb : b ≤ j) (x : Cells.Mask (r.tiles b).n) :
      let l := m.staged i r B c d a hn j b
      l.U x y = l.U x v := by
    let p := m.panel i r B c d a hn j b
    have he : p.m y = p.m v := hp b hb
    have hm : p.K x y = p.K x v := by simp only [CellsData.K,he]
    exact congrArg (Screen.correction s.M (r.t (b+1)) (m.staged i r B c d a hn j b).Φ) hm
  have step {V W U U' : UnitTorusOperator} (hd : V = W-D) (hu : U = U') :
      V+U = W+U'-D := by rw [hd,hu]; abel
  induction k with
  | zero => exact fun x => step hD (ha 0 hk x)
  | succ k ih =>
    exact fun x => step (ih (Nat.le_of_succ_le hk) (fun _ => true)) (ha (k+1) hk x)

theorem tape_line {φ : UnitTorusMollifier} {z : UnitTorus} {R w : ℝ}
    (q : Response φ i.positive z R w) (u : ℝ)
    (hp : m.Preserves i r B c d a hn j v y)
    (hy : y 0 = v 0 + (u:ℂ) • φ.coordinateProfile i.positive (direction z R w))
    (hv : Clear i B (v 0)) (hc : Clear i B (y 0)) (x : Cells.Mask (r.tiles j).n) :
    let f := (m.staged i r B c d a hn j j).sample x
    Response.Line φ i.positive z R w f v f y (coupling i.strength i.ε) u := by
  refine ⟨rfl,m.insert_step i r B c d a hn j hp _ (initial_step i B c d j _ ?_ hy hv hc)
    j le_rfl x⟩
  intro b
  simp only [ContinuousMap.smul_apply,smul_eq_mul,q.profile,
    Complex.mul_im,Complex.ofReal_im,zero_mul,mul_zero,add_zero]

end Critical.Shield.Method
