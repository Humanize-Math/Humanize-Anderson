import Critical.CollarParameters
import Critical.MaskBank

/-! The cell enlargement and the polynomial loss are chosen last.
Changing those two parameters leaves all the tests and the geometric
ratio of successive radii unchanged. -/

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {β : ℝ} {q : Plan β} (m : Method q.setup) (φ : UnitTorusMollifier) (L B : ℝ)

structure ReadyBasis (m : Method q.setup) (φ : UnitTorusMollifier) (L B : ℝ) : Prop where
  power : 83 ≤ q.p
  spread : 32*Collar.enlarge (m.separation φ L B) < q.R
  normalized : Collar.normalized m

/-- Increase the original reserve and keep the full input scale mesh. -/
def enlarged : Plan β :=
  {q with
   p := max 83 q.p
   R := 32*Collar.enlarge (m.separation φ L B) + q.R
   spread := add_pos (mul_pos (by norm_num)
     (zero_lt_one.trans_le (Collar.enlarge_ge (m.separation_pos φ L B)))) q.spread}

/-- The local definition of the masks is unchanged. -/
def reuse : Method (m.enlarged φ L B).setup :=
  ⟨⟨m.D,m.moment,m.width⟩,m.d,m.probes,m.C,m.size,m.H,m.pos⟩

theorem separation_reuse : (m.reuse φ L B).separation φ L B = m.separation φ L B := rfl

theorem reuse_ready (h : Collar.normalized m) : (m.reuse φ L B).ReadyBasis φ L B where
  power := le_max_left _ _
  spread := lt_add_of_pos_right _ q.spread
  normalized := h

theorem replan (h : Collar.normalized m) :
    ∃ (q' : Plan β) (m' : Method q'.setup),
      m'.ReadyBasis φ L B ∧ q'.δ = q.δ ∧ q'.g = q.g ∧ q'.M = q.M ∧ q'.K = q.K ∧
        q.p ≤ q'.p ∧ q.R < q'.R ∧ m'.d = m.d ∧ m'.probes = m.probes ∧ m'.C = m.C ∧
        m'.H = m.H ∧ m'.width.B = m.width.B ∧ m'.separation φ L B = m.separation φ L B := by
  refine ⟨m.enlarged φ L B,m.reuse φ L B,m.reuse_ready φ L B h,rfl,rfl,rfl,rfl,
    le_max_right _ _,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact lt_add_of_pos_left _ (mul_pos (by norm_num)
    (zero_lt_one.trans_le (Collar.enlarge_ge (m.separation_pos φ L B))))

theorem bank (q : Plan β) (b : Bank) (d : Density) {C H : ℝ} (hC : 0 < C) (hH : 0 < H) :
    ∃ (q' : Plan β) (m' : Method q'.setup),
      m'.ReadyBasis φ L B ∧ q'.δ = q.δ ∧ q'.g = q.g ∧ q'.M = q.M ∧ q'.K = q.K ∧
        q.p ≤ q'.p ∧ q.R < q'.R ∧ m'.d = d ∧ m'.probes = b.tests ∧ m'.C = C ∧ m'.H = H := by
  let v := (control q.setup).some
  let u := b.method v d hC hH
  have hn : Collar.normalized (q := q) u := fun w _ _ k y => (b.list k).norm_le w y
  obtain ⟨q',m',hc,hδ,hg,hM,hK,hp,hR,hd,ht,hC',hH',_⟩ := replan (q := q) u φ L B hn
  exact ⟨q',m',hc,hδ,hg,hM,hK,hp,hR,hd,ht,hC',hH'⟩

theorem choose_basis (b : Bank) (d : Density) {C H δ g M K : ℝ}
    (hβ : 0 < β) (hu : β ≤ 1) (hδ : 0 < δ) (hs : 10*δ ≤ 1/8)
    (hg : 0 < g) (ht : g ≤ 10*δ/2) (hM : 24 ≤ M) (hK : 0 < K)
    (hC : 0 < C) (hH : 0 < H) :
    ∃ (q : Plan β) (m : Method q.setup),
      m.ReadyBasis φ L B ∧ q.δ = δ ∧ q.g = g ∧ q.M = M ∧ q.K = K ∧
        m.d = d ∧ m.probes = b.tests ∧ m.C = C ∧ m.H = H := by
  let q : Plan β := ⟨hβ,hu,δ,hδ,hs,g,hg,ht,M,hM,K,83,1,hK,zero_lt_one⟩
  obtain ⟨q',m',hc,hδ',hg',hM',hK',_,_,hh⟩ := bank φ L B q b d hC hH
  exact ⟨q',m',hc,hδ',hg',hM',hK',hh⟩

theorem exists_basis (hβ : 0 < β) (hu : β ≤ 1) {C H : ℝ} (hC : 0 < C) (hH : 0 < H) :
    ∃ (q : Plan β) (m : Method q.setup), m.ReadyBasis φ L B ∧ m.C = C ∧ m.H = H := by
  let b : Bank := { m := 1, list := fun _ => pulse φ }
  obtain ⟨q,m,h,_,_,_,_,_,_,hc,hh⟩ :=
    choose_basis φ L B b (Density.normalize φ) (δ := 1/100) (g := 1/100)
      (M := 24) (K := 1) hβ hu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl zero_lt_one hC hH
  exact ⟨q,m,h,hc,hh⟩

end Critical.Shield.Method
