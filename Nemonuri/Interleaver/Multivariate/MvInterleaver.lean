module


public import Nemonuri.Interleaver.Multivariate.IsAllCompEq
public import Nemonuri.Interleaver.AreHConnected


@[expose] public section

set_option autoImplicit false


namespace Nemonuri

universe u


structure MvInterleaver (cats: List (Interleaver.Cat.{u})) : Type (u+1) where
  toPre: PreMvInterleaver cats
  valid: toPre.IsAllCompEq

namespace MvInterleaver

open PreMvInterleaver

def ofNil : MvInterleaver [] where
  toPre := .nil
  valid := IsAllCompEq.of_nil _

def ofSingleton {cat: Interleaver.Cat.{u}} (ind: cat → Bool) : MvInterleaver [cat] where
  toPre := .cons cat ind [] (fun x => nomatch x) (.nil)
  valid := IsAllCompEq.of_singleton _

def ofInterleaver {cat1 cat2: Interleaver.Cat.{u}} (il: Interleaver cat1 cat2) : MvInterleaver [cat1, cat2] where
  toPre := .ofInterleaver il
  valid := IsAllCompEq.of_ofInterleaver il

def toInterleaver {cat1 cat2: Interleaver.Cat.{u}} (mvil: MvInterleaver [cat1, cat2]) : Interleaver cat1 cat2 := mvil.toPre.getInterleaver Fin2.fz Fin2.last

theorem toInterleaver_ofInterleaver_leftInverse {cat1 cat2: Interleaver.Cat.{u}}
  : Function.LeftInverse (toInterleaver: MvInterleaver [cat1, cat2] → _) (ofInterleaver) := by
  intro il
  apply Interleaver.ext_left
  intro x
  dsimp [ofInterleaver, toInterleaver, Fin2.last, PreMvInterleaver.ofInterleaver]
  simp [PreMvInterleaver.getInterleaver]
  cbv


def extend {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver cats) (cat: Interleaver.Cat) (idx: Fin2 cats.length) (il: Interleaver cat (cats.get2 idx)) (req: il.AreConnected (mvil.toPre.getInterleaver idx idx)) : MvInterleaver (cat::cats) where
  toPre := mvil.toPre.extend cat idx il
  valid := mvil.valid.extend cat idx il req


structure ConnectionStruct {cats: List (Interleaver.Cat.{u})} (cat: Interleaver.Cat) (mvil: MvInterleaver cats) where
  index: Fin2 cats.length
  interleaver: Interleaver cat (cats.get2 index)


def IsConnection {cats: List (Interleaver.Cat.{u})} {mvil: MvInterleaver cats} {cat: Interleaver.Cat} (s: ConnectionStruct cat mvil) : Prop :=
  s.interleaver.AreConnected (mvil.toPre.getInterleaver s.index s.index)

section IsConnectionSection

variable {cats: List (Interleaver.Cat.{u})} {mvil: MvInterleaver cats} {cat: Interleaver.Cat} {s: ConnectionStruct cat mvil}

namespace IsConnection

theorem areConnected (h: IsConnection s) : s.interleaver.AreConnected (mvil.toPre.getInterleaver s.index s.index) := h

theorem of_areConnected (idx: Fin2 cats.length) (req: s.interleaver.AreConnected (mvil.toPre.getInterleaver s.index idx)) : IsConnection s := by
  dsimp [IsConnection]
  exact mvil.valid.isAllConnected.areConnected_of_areConnected s.index _ s.interleaver _ req s.index

theorem areConnected_at (h: IsConnection s) (idx: Fin2 cats.length) : s.interleaver.AreConnected (mvil.toPre.getInterleaver s.index idx) := by
  dsimp [IsConnection] at h
  exact mvil.valid.isAllConnected.areConnected_of_areConnected s.index _ s.interleaver _ h idx


end IsConnection

theorem isConnection_iff_exists_areConnected : (IsConnection s) ↔ ∃idx, s.interleaver.AreConnected (mvil.toPre.getInterleaver s.index idx) := by
  constructor <;> try simp
  · dsimp [IsConnection]
    intro _
    exists s.index
  · intro idx lm1
    exact IsConnection.of_areConnected idx lm1


end IsConnectionSection


structure Connection {cats: List (Interleaver.Cat.{u})} (cat: Interleaver.Cat) (mvil: MvInterleaver cats) extends toStruct: ConnectionStruct cat mvil where
  valid: IsConnection toStruct



def cons {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver cats) {cat: Interleaver.Cat} (conn: Connection cat mvil) : MvInterleaver (cat::cats) :=
  mvil.extend cat conn.index conn.interleaver conn.valid.areConnected

def tail {cat: Interleaver.Cat.{u}} {cats: List (Interleaver.Cat.{u})} : MvInterleaver (cat::cats) → MvInterleaver cats
  | ⟨(.cons _ _ _ _ pmvil), lm1⟩ => ⟨pmvil, lm1.of_cons⟩

theorem tail_getInterleaver {cat: Interleaver.Cat.{u}} {cats: List (Interleaver.Cat.{u})} {idx1 idx2: Fin2 cats.length} (mvil: MvInterleaver (cat::cats))
  : mvil.tail.toPre.getInterleaver idx1 idx2 = mvil.toPre.getInterleaver idx1.fs idx2.fs := by
  rcases mvil with ⟨pmvil, vaild⟩
  rcases pmvil
  simp [tail, PreMvInterleaver.getInterleaver]

theorem cons_getInterleaver {cats: List (Interleaver.Cat.{u})} {idx1 idx2: Fin2 cats.length} (mvil: MvInterleaver cats) {cat: Interleaver.Cat} (conn: Connection cat mvil)
  : (mvil.cons conn).toPre.getInterleaver idx1.fs idx2.fs = mvil.toPre.getInterleaver idx1 idx2 := by
  rcases mvil with ⟨pmvil, vaild⟩
  dsimp [cons, extend, PreMvInterleaver.extend]
  simp [PreMvInterleaver.getInterleaver]


def head {cat1 cat2: Interleaver.Cat.{u}} {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver (cat1::cat2::cats)) : Connection cat1 mvil.tail where
  index := Fin2.fz
  interleaver := mvil.toPre.getInterleaver Fin2.fz Fin2.fz.fs
  valid := by
    have lm1 := mvil.valid.isAllConnected Fin2.fz Fin2.fz.fs Fin2.fz.fs
    dsimp [AreConnectedTriple] at lm1
    dsimp [IsConnection]
    rw [tail_getInterleaver]
    exact lm1


structure MvConnectionStruct {cats1 cats2: List (Interleaver.Cat.{u})} (mvil1: MvInterleaver cats1) (mvil2: MvInterleaver cats2) where
  --indexL1: Fin2 cats1.length
  indexR1: Fin2 cats1.length
  indexL2: Fin2 cats2.length
  --indexR2: Fin2 cats2.length

inductive IsMvConnection {cats1 cats2: List (Interleaver.Cat.{u})} {mvil1: MvInterleaver cats1} {mvil2: MvInterleaver cats2} (s: MvConnectionStruct mvil1 mvil2) : Prop where
  | intro (indexL1: Fin2 cats1.length) (indexR2: Fin2 cats2.length)
          (areHConnected: (mvil1.toPre.getInterleaver indexL1 s.indexR1).AreHConnected (mvil2.toPre.getInterleaver s.indexL2 indexR2))

--(type_eq: cats1.get2 s.indexR1 = cats2.get2 s.indexL2)

namespace IsMvConnection

variable {cats1 cats2: List (Interleaver.Cat.{u})} {mvil1: MvInterleaver cats1} {mvil2: MvInterleaver cats2} {s: MvConnectionStruct mvil1 mvil2}

theorem type_eq (h: IsMvConnection s) : cats1.get2 s.indexR1 = cats2.get2 s.indexL2 := by
  rcases h with ⟨_,_,lm1⟩
  rw [← Interleaver.Cat.carrier_injective.eq_iff]
  exact lm1.type_eq



end IsMvConnection

/-
structure IsMvConnection {cats1 cats2: List (Interleaver.Cat.{u})} {mvil1: MvInterleaver cats1} {mvil2: MvInterleaver cats2} (s: MvConnectionStruct mvil1 mvil2) : Prop where
  type_eq: cats1.get2 s.indexR1 = cats2.get2 s.indexL2
  areConnected: (mvil1.toPre.getInterleaver s.indexL1 s.indexR1).AreConnected (mvil2.toPre.getInterleaver s.indexL2 s.indexR2 |> cast (by simp [type_eq]) : Interleaver (cats1.get2 s.indexR1) (cats2.get2 s.indexR2))
-/

structure MvConnection {cats1 cats2: List (Interleaver.Cat.{u})} (mvil1: MvInterleaver cats1) (mvil2: MvInterleaver cats2) extends toStruct: MvConnectionStruct mvil1 mvil2 where
  valid: IsMvConnection toStruct


namespace Connection


variable {cats: List (Interleaver.Cat.{u})} {cat: Interleaver.Cat} {mvil: MvInterleaver cats}

def changeIndex (conn: Connection cat mvil) (idx: Fin2 cats.length) : Connection cat mvil where
  index := idx
  interleaver := conn.interleaver.comp (mvil.toPre.getInterleaver conn.index idx)
  valid := by
    dsimp [IsConnection]
    refine Interleaver.AreConnected.comp_left ?_ ?_
    · exact conn.valid.areConnected_at idx
    · exact mvil.valid.isAllConnected conn.index idx idx

@[defeq]
theorem changeIndex_index {conn: Connection cat mvil} {idx: Fin2 cats.length}
  : (conn.changeIndex idx).index = idx :=
  rfl


def replaceRight (conn: Connection cat mvil) {cats2: List (Interleaver.Cat.{u})} (mvil2: MvInterleaver cats2) (mvcon: MvConnection mvil mvil2) : Connection cat mvil2 where
  index := mvcon.indexL2
  interleaver := (conn.changeIndex mvcon.indexR1).interleaver |> cast (by
    dsimp [changeIndex_index]
    congr 2
    exact mvcon.valid.type_eq)
  valid := by
    rcases mvcon with ⟨⟨idxR1, idxL2⟩, lm1⟩
    dsimp
    rcases lm1 with ⟨idxL1, idxR2, lm1⟩
    dsimp at lm1
    refine IsConnection.of_areConnected idxR2 ?_
    dsimp [changeIndex]
    have lm5 := conn.valid.areConnected_at idxR1
    have lm6 := mvil.valid.isAllConnected conn.index idxL1 idxR1
    dsimp [AreConnectedTriple] at lm6
    replace lm6 := lm6.comp_left lm1.areConnected_right
    rw [mvil.valid.comp_eq] at lm6
    replace lm5 := lm5.comp_left lm6
    revert lm5
    apply Eq.mp
    congr 1
    · exact lm1.type_eq
    · erw [heq_cast_iff_heq]
    · rw! (castMode := .all) [lm1.type_eq]
      simp [Interleaver.id_comp]



/-
    · rw! [← lm1]
      simp
    · rw! [lm1]
      simp
-/

    --rw! (castMode := .all) [lm1] at lm5
    --simp at lm5

      --specialize lm5 idxL1.fs
      --replace lm2 := lm2.symm_symm

/-
    dsimp [IsConnection]
    rcases mvcon with ⟨⟨idxR1, idxL2⟩, lm1⟩
    dsimp
    rcases lm1 with ⟨lm1, idxL1, idxR2, lm2⟩
    dsimp at lm1 lm2
    dsimp [changeIndex]
    rw! (castMode := .all) [← lm1]
    simp
    refine Interleaver.AreConnected.comp_left ?_ ?_
    · exact conn.valid.areConnected_at _
    ·
-/

def tail {cat1 cat2: Interleaver.Cat} {mvil: MvInterleaver (cat1::cat2::cats)} (conn: Connection cat mvil) : Connection cat mvil.tail :=
  let mvcon : MvConnection mvil mvil.tail := {
    indexL2 := Fin2.fz
    indexR1 := Fin2.fz.fs
    valid := by
      constructor; rotate_left
      · exact Fin2.fz.fs
      · exact Fin2.fz
      constructor; rotate_left
      · simp
      · rw [mvil.tail_getInterleaver]
        simp
        conv =>
          arg 1
          erw [(mvil.toPre.getInterleaver Fin2.fz.fs Fin2.fz.fs).comp_id]
        apply Interleaver.IsSubId.areConnected
        exact mvil.toPre.getInterleaver_isSubId _}
  conn.replaceRight mvil.tail mvcon

/-
def tail {cat1 cat2: Interleaver.Cat} {mvil: MvInterleaver (cat1::cat2::cats)} (conn: Connection cat mvil) : Connection cat mvil.tail :=
  let conn2 := conn.changeIndex Fin2.last
  have lm1 : conn2.index ≠ Fin2.fz := by
    subst conn2
    dsimp [changeIndex_index, Fin2.last]
    simp
  {
    index := conn2.index.pred lm1
    interleaver := conn2.interleaver
    valid := by {
      dsimp [IsConnection]
      subst conn2
      dsimp [changeIndex]
      rw [tail_getInterleaver]
      simp [Fin2.last]
      rw! (castMode := .all) [Fin2.succ_pred]
      refine Interleaver.AreConnected.comp_left ?_ ?_
      · exact conn.valid.areConnected_at _
      · exact mvil.valid.isAllConnected _ _ _
  }}
-/


end Connection



--def head {cat: Interleaver.Cat.{u}} {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver (cat::cats)) : Connection cat mvil.tail


open Interleaver in
def insertIdx {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver cats) {cat: Interleaver.Cat} (conn: Connection cat mvil) (idx: Fin2 cats.length) : MvInterleaver (cats.insertIdx ↑idx.toFin cat) :=
  match cats with
  | [] => nomatch idx
  | cat2::cats =>
  match idx with
  | Fin2.fz => mvil.cons conn
  | Fin2.fs idx => (loop mvil conn idx.fs).val
  where
    loop {cat2: Interleaver.Cat} {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver (cat2::cats))
         {cat1: Interleaver.Cat} (conn: Connection cat1 mvil) (idx: Fin2 (cat2::cats).length)
         : { mvilR: MvInterleaver ((cat2::cats).insertIdx ↑idx.toFin cat1) // (mvil.toPre.getInterleaver Fin2.last Fin2.last).AreHConnected (mvilR.toPre.getInterleaver (Fin2.last.cast ((cat2::cats).fin2_insertIdx_length _ |>.symm)) (Fin2.last.cast ((cat2::cats).fin2_insertIdx_length _ |>.symm))) } :=
      match idx with
      | Fin2.fz => ⟨mvil.cons conn, by {
        dsimp [MvInterleaver.cons, MvInterleaver.extend]
        rw [mvil.toPre.getInterleaver_extend_last]
        refine AreHConnected.of_isSubId_heq ?_ ?_ ?_
        · exact mvil.toPre.getInterleaver_isSubId _
        · simp [Fin2.last]
        · rfl}⟩
      | Fin2.fs idx =>
      match cats with
      | [] => nomatch idx
      | cat3::cats =>
        let ⟨mvil2, lm1⟩ := loop mvil.tail conn.tail idx
        let mvcon : mvil.tail.MvConnection mvil2 := {
          indexR1 := Fin2.last
          indexL2 := Fin2.last.cast ((cat3::cats).fin2_insertIdx_length _ |>.symm)
          valid := by
            simp
            constructor; rotate_left
            · exact Fin2.last
            · exact Fin2.last.cast ((cat3::cats).fin2_insertIdx_length _ |>.symm)
            · dsimp
              exact lm1 }
        let conn2 : Connection cat2 mvil2 := mvil.head.replaceRight mvil2 mvcon
        ⟨mvil2.cons conn2, by {
          dsimp
          rw [mvil.tail_getInterleaver] at lm1
          revert lm1
          apply Eq.mp
          congr 1
          <;> try (
            congr 1
            conv =>
              lhs
              rw [← @List.get2_fs _ cat2]
            congr
            conv =>
              rhs
              erw [Fin2.cast_eq_cast]
            rw [eq_cast_iff_heq, Fin2.cast_eq_cast]
            dsimp [Fin2.last]
            congr
            · rw [List.fin2_insertIdx_length]
              simp
            · simp
          )
          · conv =>
              arg 1
              rw [← mvil2.cons_getInterleaver conn2]
            congr
            <;> (
              conv =>
                rhs
                erw [Fin2.cast_eq_cast]
              rw [eq_cast_iff_heq, Fin2.cast_eq_cast]
              dsimp [Fin2.last]
              congr
              · rw [List.fin2_insertIdx_length]
                simp
              · simp )}⟩




/-
  match cats with
  | [] => nomatch idx
  | cat2::cats =>
  match idx with
  | Fin2.fz => mvil.cons conn
  | Fin2.fs idx =>
-/
/-
  | [cat2] =>
    match idx with
    | Fin2.fz => mvil.cons conn
  | cat1::cat2::cats =>
  where
    loop
-/
/-
    match idx with
    | Fin2.fz => mvil.cons conn
    | Fin2.fs Fin2.fz =>
      let mvil2 := mvil.tail.cons conn.tail
      let conn2 : Connection cat1 mvil2 := mvil.head.replaceRight mvil2 {
        indexL2 := Fin2.fz.fs
        indexR1 := Fin2.fz
        valid := by
          constructor; rotate_left
          · exact Fin2.fz
          · exact Fin2.fz.fs
          · simp
            refine AreHConnected.of_isSubId_heq ?_ rfl ?_
            · exact mvil.tail.toPre.getInterleaver_isSubId _
            · subst mvil2
              simp [cons_getInterleaver]
              rfl}
      mvil2.cons conn2
    | Fin2.fs (Fin2.fs idx) =>
    match cats with
    | [] => nomatch idx
    | cat3::cats =>
      let mvil2 : MvInterleaver _ := insertIdx mvil.tail conn.tail idx.fs
      by dsimp
-/
      --let conn2 : Connection cat2 mvil2 := mvil.tail.head.replaceRight mvil2
      --let mvil2 : MvInterleaver _ :=
/-
      let mvil2 : MvInterleaver _ := insertIdx mvil.tail conn.tail idx.fs
      let mconns : mvil.tail.MvConnectionStruct mvil2 := ⟨Fin2.fz, Fin2.fz⟩
      let conn2 (req: IsMvConnection mconns) : Connection cat1 mvil2 := mvil.head.replaceRight mvil2 ⟨mconns, req⟩
      (fun req => mvil2.cons (conn2 req)) <| (by {
        constructor; rotate_left
        · exact mconns.indexR1
        · exact mconns.indexL2
        · clear conn2
          subst mconns mvil2
          simp
          rename_i idx2
          clear idx2
          revert cat1 cat2
          induction cats with
          | nil => contradiction
          | cons cat3 cats lm1 =>
            intro cat1 cat2 mvil conn
      })
-/
      --let conn2 mconn : Connection cat1 mvil2 := mvil.head.replaceRight mvil2 mconn
      --by dsimp

      -- MvInterleaver (cat1 :: cat :: cat2 :: cats)
/-
      let mvil2 : MvInterleaver ((cat2::cats).insertIdx (↑idx.toFin) cat) := insertIdx mvil.tail conn.tail idx
      have lm1 : ((cat2::cats).insertIdx (↑idx.toFin) cat).length = ((cat2::cats).length + 1) := by
        refine List.length_insertIdx_of_le_length ?_ _
        apply Nat.le_of_lt
        exact idx.toFin.is_lt
      let mconns : MvConnectionStruct mvil.tail mvil2 := ⟨Fin2.last, Fin2.last.cast lm1.symm⟩
      let conn2 (req: IsMvConnection mconns) : Connection cat1 mvil2 := mvil.head.replaceRight mvil2 ⟨mconns, req⟩
      (fun req => mvil2.cons (conn2 req)) (by {
        clear conn2
        constructor; rotate_left
        · exact mconns.indexR1
        · exact mconns.indexL2
        · have (eq := lm2) idx2 := mconns.indexL2
          subst mconns
          simp at lm2 ⊢
          rw [← lm2]
          have (eq := lm3) mvil2_1 := mvil2
          subst mvil2
          rw [← lm3]
          revert mvil2_1
          intro mvil2 lm3
          dsimp at idx
        --subst mconns
        --generalize lm2: Fin2.cast lm1.symm Fin2.last = idx2

      })
-/
/-
      let mconns : MvConnectionStruct mvil mvil2 := ⟨Fin2.last, Fin2.last.cast lm1.symm⟩
      let conn2 (req: IsMvConnection mconns) : Connection cat mvil2 := conn.replaceRight mvil2 ⟨mconns, req⟩
      by {
        dsimp
        refine mvil2.cons (conn2 ?_)
      }
-/
      --(fun req => mvil2.cons (conn2 req)) (by)
/-
      let mvcon : MvConnection mvil mvil2 := {
        indexL2 := Fin2.last.cast lm1.symm
        indexR1 := Fin2.last
        valid := by
          constructor; rotate_left
          · exact Fin2.last
          · exact (Fin2.last.cast lm1.symm)
          · simp
            refine AreHConnected.of_isSubId_heq ?_ ?_ ?_
            · exact mvil.toPre.getInterleaver_isSubId _
            · dsimp [Fin2.last]
              clear mvil2
              rename_i idx2
              clear idx2
              revert cat1 cat2
              induction cats with
              | nil =>
                intro cat1 cat2 mvil conn idx lm1
                dsimp [Fin2.last]
                revert lm1
                simp
                rcases idx with _ | _
                · simp
                · contradiction
              | cons cat3 cats2 lm2 =>
                intro cat1 cat2 mvil conn idx
                dsimp [Fin2.last]
                rcases idx with _ | ⟨idx⟩
                · simp
                · simp
                  intro lm1
                  specialize lm2 cat2 cat3 mvil.tail conn.tail idx lm1
                  generalize lm3: Fin2.cast lm1.symm Fin2.last.fs = idx2 at lm2
                  refine Eq.trans lm2 ?_
                  have lm4 : (cat2::cat3::cats2).length + 1 = ((cat2::cat3::cats2).insertIdx (↑idx.fs.toFin) cat).length := by simp [lm1]
                  suffices goal: Fin2.cast lm4 Fin2.last.fs.fs = idx2.fs from by
                    erw [goal]
                    simp
                  rw [← lm3]
                  erw [Fin2.cast_eq_cast, cast_eq_iff_heq]
                  congr
                  · exact lm1.symm
                  · rw [Fin2.cast_eq_cast]
                    simp
            · subst mvil2
/-
          constructor; rotate_left
          ·
          · simp
            let : DecidableEq ((cat1 :: cat2 :: cats).get2 Fin2.last).carrier := Classical.decEq _
            refine Interleaver.AreConnected.comp_left ?_ ?_
            ·
-/
/-
            conv =>
              arg 1
              rw [Interleaver.IsSubId.comp_right_eq_right_of_areConnected ?h1 _ ?h2]
-/
            --subst mvil2
            --have := Interleaver.IsSubId.
          }
-/

  --| cat2::cats =>
/-
  match idx with
  | Fin2.fz => mvil.cons conn
  | Fin2.fs idx =>
    let conn2 := conn.tail
    let mvil2 : MvInterleaver (cats.insertIdx ↑idx.toFin cat) := insertIdx mvil.tail mvil.head idx
    by skip
-/
  --(mvil.cons conn)
/-
  let ⟨pmvil, lm1⟩ := mvil
  match cats, pmvil with
  | [cat], pmvil =>
    match idx with
    | Fin2.fz =>
      let mvil : MvInterleaver [cat] := ⟨pmvil, lm1⟩
      mvil.cons conn
  | cat2::cat3::cats, pmvil =>
    match idx with
    | Fin2.fz =>
      let mvil : MvInterleaver _ := ⟨pmvil, lm1⟩
      mvil.cons conn
    | Fin2.fs idx =>
      match pmvil with
      | .cons _ ind _ ilMap pmvil =>
        let mvil : MvInterleaver (cat3::cats) := ⟨pmvil, lm1.of_cons⟩
        let conn2 : Connection mvil cat := {
          index := Fin2.last
          interleaver := co
        }
-/


/-
def insertIdx {cats: List (Interleaver.Cat.{u})} (mvil: MvInterleaver cats) {cat: Interleaver.Cat} (conn: Connection cat mvil) (idx: Fin2 cats.length) : MvInterleaver (cats.insertIdx ↑idx.toFin cat) :=
  match cats with
  | [cat] =>
    match idx with
    | Fin2.fz => mvil.cons conn
  | cat1::cat2::cats =>
    match idx with
    | Fin2.fz => mvil.cons conn
    | Fin2.fs idx =>
    let mvil2 := insertIdx mvil.tail conn.tail idx
    let conn2 : Connection cat mvil2 := {
      index :=
    }
-/
    --mvil2.cons mvil.head




/-

-/
        --let ⟨⟨cIdx, il⟩, lm2⟩ := conn
        --let x := insertIdx ⟨pmvil, lm1.of_cons⟩ conn idx




@[elab_as_elim]
def recCons.{um}
  {motive: (cats: List Interleaver.Cat.{u}) → (mvil: MvInterleaver cats) → Sort um}
  (nil: motive [] (.ofNil))
  (single: (cat: Interleaver.Cat) → (ind: cat → Bool) → motive [cat] (.ofSingleton ind))
  (cons: (cats: List Interleaver.Cat.{u}) → (mvil: MvInterleaver cats) → (motive cats mvil) →
           (cat: Interleaver.Cat) → (conn: mvil.Connection cat) → motive (cat::cats) (mvil.cons conn))
  (cats: List Interleaver.Cat.{u}) (mvil: MvInterleaver cats)
  : motive cats mvil :=
  let ⟨pmvil, h⟩ := mvil
  match cats, pmvil with
  | [], .nil => nil
  | cat::cats, .cons _ ind _ ilMap pmvil =>
  match cats, pmvil with
  | [], .nil => single cat ind |> cast (by
    congr
    dsimp [ofSingleton]
    simp
    apply funext
    intro _
    contradiction)
  | cat2::cats, .cons _ ind2 _ ilMap2 pmvil =>
    let cats2 := cat2::cats
    let pmvil2 : PreMvInterleaver cats2 := .cons _ ind2 _ ilMap2 pmvil
    have lm1 : pmvil2.IsAllCompEq := h.of_cons
    have lm2 : (ilMap Fin2.fz).AreConnected (pmvil2.getInterleaver Fin2.fz Fin2.fz) := by
      have (eq := lm2_1) pmvil2_1 := pmvil2
      subst pmvil2
      have lm2_2 := h.isAllConnected
      rw [← lm2_1] at lm1 ⊢ lm2_2
      specialize lm2_2 Fin2.fz Fin2.fz.fs Fin2.fz.fs
      simp [AreConnectedTriple, getInterleaver] at lm2_2
      exact lm2_2
    let mvil2 : MvInterleaver cats2 := ⟨pmvil2, lm1⟩
    let conn : mvil2.Connection cat := ⟨⟨Fin2.fz, (ilMap Fin2.fz)⟩, lm2⟩
    cons cats2 mvil2 (recCons nil single cons cats2 mvil2) cat conn |> cast (by
      subst cats2 conn
      congr
      subst mvil2
      simp [MvInterleaver.cons, MvInterleaver.extend]
      dsimp [PreMvInterleaver.extend]
      simp
      refine ⟨?_, ?_, ?_⟩
      · have lm3 := h.isAllConnected
        apply funext
        specialize lm3 Fin2.fz Fin2.fz Fin2.fz.fs
        simp [AreConnectedTriple, getInterleaver] at lm3
        erw [Interleaver.areConnected_iff] at lm3
        simp [Interleaver.ofIndicator] at lm3
        intro x
        specialize lm3 x
        rw [Bool.eq_iff_iff]
        dsimp [Sharer.isSharableLeft]
        rw [Option.isSome_iff_exists]
        have lm4 := (ilMap Fin2.fz).valid.shareLeft?_areShare x
        dsimp at lm4
        simp [lm4]
        constructor
        · intro lm5
          simp [lm5] at lm3
          revert lm3
          simp
          intro _ lm6
          erw [decide_eq_true_iff] at lm6
          subst lm6
          exact id
        · intro lm5
          have lm6 req := lm3.mp ⟨x, req⟩
          simp at lm6
          exact lm6 lm5
      · apply funext
        intro idx
        have (eq := lm3) pmvil2_1 := pmvil2
        subst pmvil2
        rw [← lm3] at ⊢ lm1 lm2 h
        have lm4 := h.comp_eq Fin2.fz Fin2.fz.fs idx.fs
        simp [getInterleaver] at lm4
        erw [Interleaver.comp_symm, Interleaver.symm_symm, pmvil2_1.getInterleaver_symm]
        exact lm4
      · subst pmvil2
        rfl)


@[elab_as_elim]
def recConsOn.{um}
  {motive: (cats: List Interleaver.Cat.{u}) → (mvil: MvInterleaver cats) → Sort um}
  {cats: List Interleaver.Cat.{u}} (mvil: MvInterleaver cats)
  (nil: motive [] (.ofNil))
  (single: (cat: Interleaver.Cat) → (ind: cat → Bool) → motive [cat] (.ofSingleton ind))
  (cons: (cats: List Interleaver.Cat.{u}) → (mvil: MvInterleaver cats) → (motive cats mvil) →
           (cat: Interleaver.Cat) → (conn: mvil.Connection cat) → motive (cat::cats) (mvil.cons conn))
  : motive cats mvil :=
  recCons nil single cons cats mvil


def shuffleLength2 {cat1 cat2: Interleaver.Cat.{u}} (perm: Equiv.Perm (Fin2 2)) (mvil: MvInterleaver [cat1, cat2]) : MvInterleaver (List.shuffleOfPerm [cat1, cat2] perm) := by
  cases perm using Fin2.recInsertToPermOn with
  | succ _ perm lm_t dom =>
    clear lm_t
    dsimp at dom
    rcases dom with _ | ⟨dom⟩
    · exact mvil |> cast (by simp [List.shuffleOfPerm_cons, List.shuffleOfPerm_singleton])
    · exact (MvInterleaver.ofInterleaver mvil.toInterleaver.symm) |> cast (by simp [List.shuffleOfPerm_cons, List.shuffleOfPerm_singleton])



def shuffle {cats: List Interleaver.Cat.{u}} (perm: Equiv.Perm (Fin2 cats.length)) (mvil: MvInterleaver cats) : MvInterleaver (cats.shuffleOfPerm perm) := by
  cases mvil using recConsOn with
  | nil =>
    exact MvInterleaver.ofNil
  | single cat ind =>
    exact (MvInterleaver.ofSingleton ind) |> cast (by
      congr 1
      simp [List.shuffleOfPerm_singleton])
  | cons cats mvil lm_t cat conn =>
    clear lm_t
    cases perm using Fin2.recInsertToPermOn with
    | succ _ perm lm_t dom =>
      clear lm_t
      let mvil2 := (shuffle perm mvil).insertIdx
      --MvInterleaver ((cats.shuffleOfPerm perm).insertIdx (↑dom.toFin) cat)
      --simp [List.shuffleOfPerm_cons]
/-
      cases cats with
      | nil => exact False.elim (by have idx := conn.index; contradiction)
      | cons cat2 cats =>
        cases cats with
        | nil =>
          let mvil2 := mvil.cons conn
          exact shuffleLength2 _ mvil2
        | cons cat3 cats =>
          let conn2 := mvil.head
-/

/-
    cases perm using Fin2.recInsertToPermOn with
    | succ _ perm lm_t dom =>
      clear lm_t
      simp [List.shuffleOfPerm_cons]
-/
      --clear lm_t
      --let mvil2 :=
/-
      match dom with
      | Fin2.fz =>
        let mvil2 := (shuffle perm mvil).cons (Connection.suffle perm conn)
-/

/-
def shuffleCons {cats: List Interleaver.Cat.{u}} (perm: Equiv.Perm (Fin2 cats.length)) (mvil: MvInterleaver cats) {cat: Interleaver.Cat} (conn: Connection cat mvil)
  :
-/





        --simp [List.shuffleOfPerm_cons]
        --let mvil2 := mvil.cons conn
      --
      --let mvil2 := shuffle perm mvil
      --have := List.shuffleOfPerm_cons


    --let mvil2 := shuffle0 (Fin2.eraseOfPerm (perm.symm Fin2.fz) perm)

/-
def shuffle {cats: List Interleaver.Cat.{u}} (perm: Equiv.Perm (Fin2 cats.length)) (mvil: MvInterleaver cats) : MvInterleaver (cats.shuffleOfPerm perm) := by
  induction mvil using recExtendOn with
  | nil =>
    dsimp [List.shuffleOfPerm]
    exact MvInterleaver.ofNil
  | single cat ind =>
    have lm1 : [cat] = [cat].shuffleOfPerm perm := by
      apply List.ext_get2
      simp [List.shuffleOfPerm_length, List.shuffleOfPerm_get2]
      intro idx
      congr
      dsimp
      subsingleton
    exact (MvInterleaver.ofSingleton ind) |> cast (congrArg MvInterleaver lm1)
  | extend cats _ toMvil cat idx il lm1 =>
    dsimp at perm
    specialize toMvil (Fin2.eraseOfPerm Fin2.fz perm)
-/




end MvInterleaver


end Nemonuri

end
