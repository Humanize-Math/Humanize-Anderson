import PaperAlignment.SingleWaveNode
import Critical.NodePlace

/-! Spectral averaging for a shifted real quadratic test, on the full
comparison world. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped ContinuousMap FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable (f₀ : RealVector)
section
variable {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)


open Collar.Node


variable {c₀ : ℝ} (e : Schedule c₀) (m₀ u v : ℕ) (t : Fin (r.tiles j).n)
  {q : Rates e.budget} {p : Activation q} (o : ActiveRadius e.β (scale m₀))
  {z : UnitTorus} {R w ρ M h F : ℝ} {E : Set UnitTorus}
def waveDifference (z : Experiment j (r.tiles j).n) :=
  waveSigned f₀ (m.staged i r B c d a hn j j) z.1 t z.2.1 e m₀ u v

theorem wave_difference_zero (z : Experiment j (r.tiles j).n)
    (hz : z.2.1 ∉ m.event i r B c d a hn j t) :
    m.waveDifference f₀ i r B c d a hn j e m₀ u v t z = 0 := by
  have he := (m.panel i r B c d a hn j j).sample_eq (m.staged i r B c d a hn j j)
    rfl t z.1 (ω := z.2.1) hz
  rw [waveDifference,waveSigned,waveObs,waveObs,nodes,nodes,he,sub_self]

def waveCharge (E : Set UnitTorus) (y : Experiment j (r.tiles j).n) :=
  (m.event i r B c d a hn j t).indicator (fun _ => (1:ℝ)) y.2.1 *
    Node.waveWeight f₀ (m.staged i r B c d a hn j j) y.1 y.2.2 e m₀ u v o E

theorem wave_cost (φ : UnitTorusMollifier) {G : KineticMatrix} (hG : matrixCube G (1/8))
    (fit : Fits s N n m.width.B) (hg : s.Good N n) (hn' : 2 ≤ n)
    (hp : Principal (matrixKinetic G hG)) (hB : 0 < B) (hτ : τ*(|c-1| + B/i.ε^2) ≤ 1/8)
    (hj : j < r.k) (hc : Large M uniformCost s.δ n)
    (h₁ : Ranges M n w R ρ z E) (h₂ : Rate 8 n s.δ h (coupling i.strength i.ε))
    (hw : w = Real.sqrt (r.t (j+1)/2))
    (hs : i.ε*φ.radius ≤ R) (hm : h*(w^2)⁻¹ ≤ (B/2)/i.ε^2)
    (hd : ∀ x, (matrixKinetic G hG).D (unitTorusDomainConjugation x) =
      unitTorusL2Conjugation ((matrixKinetic G hG).D x))
    (ht : Small e m₀) (hv : v ∈ Finset.range e.n) (hu : w^2 ≤ (e.d m₀)^2)
    (ho : w^2 = o.w^2/2)
    (hf : multiplier uniformCost s.δ*n^58 ≤ (Node.overlap F (scale m₀))⁻¹*(scale m₀)^p.p)
    (X : ℝ → Experiment j (r.tiles j).n) (b : ℝ) :
    let d := matrixKinetic G hG
    let a := matrixHeat G hG
    let l := m.staged i r B c d a hn j j
    m.Straight i r B c d a hn j φ z R w b h X →
    ExteriorAt l (X b).1 t (X b).2.1 (X b).2.2 z ρ →
    Nonempty (ExtraLift.Collar (fun y => |m.waveDifference f₀ i r B c d a hn j e m₀ u v t (X y)|)
      b h (m.waveCharge f₀ i r B c d a hn j e m₀ u v t o E (X b))
      (siteFactor p m₀ o (field e m₀ u) (Node.overlap F (scale m₀))⁻¹)) := by
  intro d a l hx he
  rw [waveCharge]
  by_cases hy : (X b).2.1 ∈ m.event i r B c d a hn j t
  swap
  · rw [Set.indicator_of_not_mem hy,zero_mul]
    refine empty_charge ?_ ?_
    · have hpos : 0 ≤ Node.overlap F (scale m₀) := by unfold Node.overlap; positivity
      have := scale_pos m₀
      unfold siteFactor
      positivity
    · intro y h
      rw [m.wave_difference_zero f₀ i r B c d a hn j e m₀ u v t _
        (mt (m.same_event i r B c d a hn j t (hx.masks y h)).mp hy),abs_zero]
  rw [Set.indicator_of_mem hy,one_mul]
  subst w
  let w := Real.sqrt (r.t (j+1)/2)
  obtain ⟨q'⟩ := Collar.response φ z i.positive hs w
  have hh := m.replay_ready i r B c hn j hG fit hg hn' hp hB hτ hj
  obtain ⟨hc₁,hc₂⟩ := hh (X b).1 (X b).2.2
  refine Node.waveSite f₀ l (X b).1 t (X b).2.1 (X b).2.2 e m₀ u v o q' hc
    (by unfold uniformCost; positivity) s.pos h₁ h₂ hG (fun _ => (hh _ _).1) hc₁ hc₂ he
    (m.reflects i r B c d a hn j hd _ _) ht hv hu ho hf _ _ ?_
  intro y h
  refine ⟨(X (b+y)).2.1,?_,?_⟩
  · rw [waveDifference,hx.fixed y h]
  · have hc' := clear_segment i B q' h₂.last hB hx.clear (hx.signal y h)
      (Set.Ioc_subset_Icc_self h) hm
    have hc₀ : Clear i B ((X b).2.1 0) := by
      apply clear_of_bounds
      intro f
      exact (clear_bounds i _ (by positivity) hx.clear f).trans
        (div_le_div_of_nonneg_right (by linarith only [hB]) (sq_nonneg _))
    exact fun _ => m.tape_line i r B c d a hn j q' y (hx.masks y h) (hx.signal y h) hc₀ hc' _


end

variable {β N n L B : ℝ} {q : Plan β} (m : Method q.setup)
  (φ : UnitTorusMollifier) (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (c : ℝ) (hn : 0 < n) (j : ℕ) (t : Fin (r.tiles j).n)
  {G : KineticMatrix} (hG : matrixCube G (1/8))


open Collar.Node

variable {c₀ : ℝ} (e : Schedule c₀) (m₀ u v : ℕ) {rr : Rates e.budget} {p : Activation rr}
  (o : ActiveRadius e.β (scale m₀))

theorem wave_transfer (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ N i n L B)
    (hq : 32*enlarge (m.separation φ L B) < q.R) (hp : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k)
    (hd : ∀ x, (matrixKinetic G hG).D (unitTorusDomainConjugation x) =
      unitTorusL2Conjugation ((matrixKinetic G hG).D x))
    (ht' : Small e m₀) (hv : v ∈ Finset.range e.n) (hu : r.t (j+1) ≤ (e.d m₀)^2)
    (ho : o.w^2 = r.t (j+1))
    (hf : multiplier uniformCost q.δ*n^58 ≤ (Node.overlap q.R (scale m₀))⁻¹*(scale m₀)^p.p)
    (hc : Large (4*q.R) uniformCost q.δ n)
    (X : ℝ → Experiment j (r.tiles j).n) (b : ℝ) :
    let d := matrixKinetic G hG
    let a := matrixHeat G hG
    let l := m.staged i r B c d a hn j j
    let z := (r.tiles j).center t
    m.Straight i r B c d a hn j φ z (m.lineRadius φ i r n j) (Real.sqrt (r.t (j+1)/2))
      b (slide n) X →
    ExteriorAt l (X b).1 t (X b).2.1 (X b).2.2 z (m.separation φ L B*n*Real.sqrt (r.t (j+1))) →
    Nonempty (ExtraLift.Collar (fun y => |m.waveDifference f₀ i r B c d a hn j e m₀ u v t (X y)|)
      b (slide n) (m.waveCharge f₀ i r B c d a hn j e m₀ u v t o ((r.tiles j).region (q.R*N) t) (X b))
      (siteFactor p m₀ o (field e m₀ u) (Node.overlap q.R (scale m₀))⁻¹)) := by
  intro d a l z hx he
  have ht := r.pos (j+1)
  have hτ : micro L B i*(|c-1| + B/i.ε^2) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (micro_pos hl hb i).le).trans
      (micro_bound hl hb i)
  have h₀ : Real.exp (-5*n) ≤ (Real.sqrt (r.t (j+1)/2))^2 := by
    rw [Real.sq_sqrt (half_pos ht).le]
    exact hg.floor.trans (div_le_div_of_nonneg_right (r.first _ hj) (by norm_num))
  have hs := sizes (m.separation_pos φ L B) hq hg.period hg.low hg.high
    (Real.sqrt_pos.mpr (half_pos ht)) h₀ (width_bounds ht).1 (width_bounds ht).2
    (hg.room r _ hj) z
  have hh := Real.sq_sqrt (half_pos ht).le
  exact m.wave_cost f₀ i r B c hn j e m₀ u v t o φ hG hg.fits hg.good hg.first hp hb hτ hj
    hc hs hg.rate rfl (Collar.domain m φ i r hl hb hg.rate.large j hj)
    (margin hl hb i (r.first _ hj) hg.rate.pos hg.cap) hd ht' hv
    (hh.trans_le ((half_le_self ht.le).trans hu)) (by rw [ho]; exact hh) hf X b hx he

end Critical.Shield.Method
